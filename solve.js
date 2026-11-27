// Fast drop-in for makefun-diff 1.0.0.
//
// The patch rule (competition spec): a text is cut after every "\n" (the only
// separator; "\r" is part of its line), a last line with no "\n" is a line too,
// and two lines are equal only when they are the same code units, newline or
// its absence included. The edit script keeps the longest common prefix of
// lines, then the longest common suffix of the lines left; between them
// Myers's greedy search runs from the first lines: for d = 0, 1, 2, ... edits
// and each diagonal k = x - y from -d to d in steps of 2, the furthest point
// a path of d edits reaches on k is either one old line past the furthest
// (d-1)-point on diagonal k - 1 (a deletion) or one new line past the
// furthest (d-1)-point on diagonal k + 1 (an insertion), whichever lies
// further into the old text, and the deletion when both reach the same point;
// a move past the end of either text is no candidate, no edge diagonal is
// pruned, and from that point the path follows every run of lines equal in
// both texts as far as it goes. The first path to reach both ends is the
// script. The patch is a line "makefun-diff/1 old=N new=M hunks=H
// deleted=D inserted=I", then each hunk's line "@ os ol ns nl" and one line
// per line it covers ("=" kept, "-" deleted, "+" inserted); each run of
// changes lists its deletions before its insertions and shows up to 3 kept
// lines before and after it, and two runs at most 6 kept lines apart share a
// hunk. A line that ends its text with no newline is written with one and
// followed by a line "%". Identical texts are the first line alone.
//
// Speed: lines are interned once to integer ids (a shared Map per line kind,
// so equal lines share one id and no string is ever compared twice), the
// search runs on Int32Arrays with no allocation in its inner loop, the full
// V history is kept for an exact backtrack, and the patch is rendered from
// the split parts without ever rebuilding a line string.

const KEEP = 0;
const DEL = 1;
const INS = 2;

// Scratch space for the search's V rows, kept between calls and reused:
// every row a call reads was written in full by that same call first (row d
// is filled for j = 0..d before it is ever read), so no value from an
// earlier case is ever used. Reusing the rows only avoids reallocating and
// zeroing ~30 MB of Int32Arrays per case; no answer or part of one is kept.
const rowPool = [];

export function run(input) {
  const oldText = input.old;
  const newText = input.new;

  // --- Tokenize and intern -------------------------------------------------
  // split('\n') cuts after every "\n". parts[i] for i < last is a line with
  // its "\n" (its content is parts[i]); parts[last], when non-empty, is the
  // last line with no "\n". Lines are interned by their content: lines with
  // a "\n" through mapNL, bare last lines through mapBare, both sharing one
  // id counter, so a bare line never collides with a "\n" line of the same
  // content and equal lines in both texts share one id.
  const oldParts = oldText.split('\n');
  const newParts = newText.split('\n');
  const oldLast = oldParts.length - 1;
  const newLast = newParts.length - 1;
  const nOld = oldLast + (oldParts[oldLast] !== '' ? 1 : 0);
  const nNew = newLast + (newParts[newLast] !== '' ? 1 : 0);

  const mapNL = new Map();
  const mapBare = new Map();
  let nextId = 0;

  const oldIds = new Int32Array(nOld);
  for (let i = 0; i < oldLast; i++) {
    const p = oldParts[i];
    let id = mapNL.get(p);
    if (id === undefined) {
      id = nextId++;
      mapNL.set(p, id);
    }
    oldIds[i] = id;
  }
  if (oldParts[oldLast] !== '') {
    const p = oldParts[oldLast];
    let id = mapBare.get(p);
    if (id === undefined) {
      id = nextId++;
      mapBare.set(p, id);
    }
    oldIds[oldLast] = id;
  }

  const newIds = new Int32Array(nNew);
  for (let i = 0; i < newLast; i++) {
    const p = newParts[i];
    let id = mapNL.get(p);
    if (id === undefined) {
      id = nextId++;
      mapNL.set(p, id);
    }
    newIds[i] = id;
  }
  if (newParts[newLast] !== '') {
    const p = newParts[newLast];
    let id = mapBare.get(p);
    if (id === undefined) {
      id = nextId++;
      mapBare.set(p, id);
    }
    newIds[newLast] = id;
  }

  // --- Common prefix, then common suffix of the lines left -----------------
  let pre = 0;
  const preMax = nOld < nNew ? nOld : nNew;
  while (pre < preMax && oldIds[pre] === newIds[pre]) pre++;
  let suf = 0;
  const sufMaxOld = nOld - pre;
  const sufMaxNew = nNew - pre;
  const sufMax = sufMaxOld < sufMaxNew ? sufMaxOld : sufMaxNew;
  while (suf < sufMax && oldIds[nOld - 1 - suf] === newIds[nNew - 1 - suf]) suf++;

  // The middle the search runs on (zero-copy views of the id arrays).
  const a = oldIds.subarray(pre, nOld - suf);
  const b = newIds.subarray(pre, nNew - suf);
  const n = a.length;
  const m = b.length;

  // --- Myers's greedy search ------------------------------------------------
  // Vs[d] is an Int32Array of length d+1 holding, at index j = (k+d)/2, the
  // furthest x a path of d edits reaches on diagonal k = 2j-d (x - y = k);
  // -1 means no path of d edits reaches that diagonal. d = 0 is the snake
  // from (0, 0). Only the diagonals a depth visits are stored, so the whole
  // history is (D+1)(D+2)/2 integers. The rows live in a scratch pool reused
  // across calls (see rowPool); each row is filled in full before it is read.
  const Vs = rowPool;
  let D = 0;
  let x = 0;
  while (x < n && x < m && a[x] === b[x]) x++;
  let v0 = Vs[0];
  if (v0 === undefined || v0.length < 1) {
    v0 = new Int32Array(1);
    Vs[0] = v0;
  }
  v0[0] = x;
  if (x !== n || x !== m) {
    let found = false;
    for (let d = 1; !found; d++) {
      const prev = Vs[d - 1];
      let v = Vs[d];
      if (v === undefined || v.length < d + 1) {
        v = new Int32Array(d + 1);
        Vs[d] = v;
      }
      // j = 0 (k = -d): insertion only, from the (d-1)-point on k+1, unless
      // that move would pass the new text's end.
      {
        const px = prev[0];
        if (px >= 0 && px + d <= m) {
          let mx = px;
          let my = px + d;
          // The my < m check is unneeded: past the new text's end b[my] is
          // undefined, which no line id equals, so the snake stops by itself.
          while (mx < n && a[mx] === b[my]) {
            mx++;
            my++;
          }
          v[0] = mx;
        } else {
          v[0] = -1;
        }
      }
      // Interior j = 1..d-1: both candidates. Deletion: one old line past
      // the (d-1)-point on k-1, unless that would pass the old text's end.
      // Insertion: one new line past the (d-1)-point on k+1, unless that
      // would pass the new text's end. The deletion wins ties; a diagonal
      // neither move reaches stays -1. The deletion candidate for cell j is
      // the insertion candidate of cell j-1, so it rides along in pxd.
      let pxd = prev[0];
      for (let j = 1, k = 2 - d; j < d; j++, k += 2) {
        const pxi = prev[j];
        const delX = pxd >= 0 && pxd + 1 <= n ? pxd + 1 : -1;
        const insX = pxi >= 0 && pxi - k <= m ? pxi : -1;
        pxd = pxi;
        let mx;
        let my;
        if (delX >= insX) {
          if (delX < 0) {
            v[j] = -1;
            continue;
          }
          mx = delX;
          my = delX - k;
        } else {
          mx = insX;
          my = insX - k;
        }
        // Follow every run of lines equal in both texts as far as it goes
        // (past the new text's end b[my] is undefined, so the snake stops).
        while (mx < n && a[mx] === b[my]) {
          mx++;
          my++;
        }
        v[j] = mx;
      }
      // j = d (k = d): deletion only, from the (d-1)-point on k-1, unless
      // that move would pass the old text's end.
      {
        const px = prev[d - 1];
        if (px >= 0 && px + 1 <= n) {
          let mx = px + 1;
          let my = px + 1 - d;
          while (mx < n && a[mx] === b[my]) {
            mx++;
            my++;
          }
          v[d] = mx;
        } else {
          v[d] = -1;
        }
      }
      // Only diagonal k = n-m can reach both ends, at index (n-m+d)/2.
      const jt = n - m + d;
      if ((jt & 1) === 0) {
        const jj = jt >> 1;
        if (jj >= 0 && jj <= d && v[jj] === n) {
          D = d;
          found = true;
        }
      }
    }
  }

  // --- Backtrack: rebuild the middle op sequence ---------------------------
  // Walk the stored V history from (n, m) back to (0, 0), re-deciding each
  // step with the same rule the forward pass used. The cell at depth d on
  // diagonal k = n-m is j = (n-m+d)/2; a deletion steps to j-1 at depth d-1,
  // an insertion keeps j. The middle holds n + ins ops, where
  // ins = (D - n + m) / 2 (and dels = (D + n - m) / 2), so the ops are
  // written straight into their final places, backwards, with the prefix and
  // suffix keeps left as the array's zeros.
  const insMid = (D - n + m) >> 1;
  const midOps = n + insMid;
  const totalOps = pre + midOps + suf;
  const ops = new Uint8Array(totalOps);
  let wpos = pre + midOps - 1;
  let cx = n;
  let cy = m;
  let cj = (n - m + D) >> 1;
  for (let d = D; d >= 1; d--) {
    const prev = Vs[d - 1];
    const k = 2 * cj - d;
    let delX = -1;
    let insX = -1;
    if (cj > 0) {
      const px = prev[cj - 1];
      if (px >= 0 && px + 1 <= n) delX = px + 1;
    }
    if (cj < d) {
      const px = prev[cj];
      if (px >= 0 && px - k <= m) insX = px;
    }
    let mx;
    let my;
    let isDel;
    if (delX >= 0 && delX >= insX) {
      isDel = true;
      mx = delX;
      my = delX - k;
    } else {
      isDel = false;
      mx = insX;
      my = insX - k;
    }
    while (cx > mx) {
      ops[wpos--] = KEEP;
      cx--;
      cy--;
    }
    if (isDel) {
      ops[wpos--] = DEL;
      cx = mx - 1;
      cy = my;
      cj = cj - 1;
    } else {
      ops[wpos--] = INS;
      cx = mx;
      cy = my - 1;
    }
  }
  while (cx > 0) {
    ops[wpos--] = KEEP;
    cx--;
    cy--;
  }

  // --- Runs of changes ------------------------------------------------------
  // A run is a maximal stretch of deletions/insertions between kept lines.
  const runs = [];
  let o = 0;
  let w = 0;
  let keeps = 0;
  let t = 0;
  let totalDel = 0;
  let totalIns = 0;
  while (t < totalOps) {
    if (ops[t] === KEEP) {
      keeps++;
      o++;
      w++;
      t++;
      continue;
    }
    const oStart = o;
    const wStart = w;
    let del = 0;
    let ins = 0;
    while (t < totalOps && ops[t] !== KEEP) {
      if (ops[t] === DEL) {
        del++;
        o++;
      } else {
        ins++;
        w++;
      }
      t++;
    }
    totalDel += del;
    totalIns += ins;
    runs.push({ oStart, del, wStart, ins, keepsBefore: keeps });
    keeps = 0;
  }
  const keepsAfterAll = keeps;

  // --- Hunks: runs at most 6 kept lines apart share one ---------------------
  const hunks = [];
  let i = 0;
  while (i < runs.length) {
    let j = i;
    while (j + 1 < runs.length && runs[j + 1].keepsBefore <= 6) j++;
    const keepBefore = runs[i].keepsBefore < 3 ? runs[i].keepsBefore : 3;
    const keepAfter =
      j + 1 < runs.length
        ? runs[j + 1].keepsBefore < 3
          ? runs[j + 1].keepsBefore
          : 3
        : keepsAfterAll < 3
          ? keepsAfterAll
          : 3;
    hunks.push({ first: i, last: j, keepBefore, keepAfter });
    i = j + 1;
  }

  // --- Render ---------------------------------------------------------------
  // A patch line is its prefix plus the line's content; a line with no
  // trailing "\n" (only a text's last line can lack one) is written with one
  // and followed by a "%" line. Lines are taken straight from the split
  // parts, never rebuilt.
  const out = [];
  out.push(
    `makefun-diff/1 old=${nOld} new=${nNew} hunks=${hunks.length} deleted=${totalDel} inserted=${totalIns}\n`,
  );
  for (const h of hunks) {
    const first = runs[h.first];
    const oFirst = first.oStart - h.keepBefore;
    const wFirst = first.wStart - h.keepBefore;
    let ol = h.keepBefore + h.keepAfter;
    let nl = h.keepBefore + h.keepAfter;
    for (let r = h.first; r <= h.last; r++) {
      ol += runs[r].del;
      nl += runs[r].ins;
      if (r > h.first) {
        ol += runs[r].keepsBefore;
        nl += runs[r].keepsBefore;
      }
    }
    out.push(`@ ${oFirst + 1} ${ol} ${wFirst + 1} ${nl}\n`);
    let oo = oFirst;
    let ww = wFirst;
    for (let q = 0; q < h.keepBefore; q++) {
      emitLine(out, oldParts, oo, '=');
      oo++;
      ww++;
    }
    for (let r = h.first; r <= h.last; r++) {
      const run = runs[r];
      for (let q = 0; q < run.del; q++) {
        emitLine(out, oldParts, oo, '-');
        oo++;
      }
      for (let q = 0; q < run.ins; q++) {
        emitLine(out, newParts, ww, '+');
        ww++;
      }
      if (r < h.last) {
        const kb = runs[r + 1].keepsBefore;
        for (let q = 0; q < kb; q++) {
          emitLine(out, oldParts, oo, '=');
          oo++;
          ww++;
        }
      }
    }
    for (let q = 0; q < h.keepAfter; q++) {
      emitLine(out, oldParts, oo, '=');
      oo++;
      ww++;
    }
  }
  return out.join('');
}

// One patch line: prefix + the line's content. parts[idx] is the line
// without its "\n" when idx < parts.length - 1; the last part is the bare
// last line, written with a "\n" and followed by a "%" line.
function emitLine(out, parts, idx, prefix) {
  const last = parts.length - 1;
  if (idx < last) {
    out.push(prefix, parts[idx], '\n');
  } else {
    out.push(prefix, parts[last], '\n%\n');
  }
}
