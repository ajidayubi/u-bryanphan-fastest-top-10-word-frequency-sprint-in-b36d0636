// Fastest Top-10 Word Frequency Sprint in Node (make.fun entry).
//
// Method, in prose: read the whole input once as a latin1 string (the input
// is ASCII: lowercase a-z words separated by space/tab/CR/LF) and scan it
// byte by byte. A word of at most 11 letters is folded into one exact
// integer code in base 27 (letters worth 1..26), so counting it needs no
// string allocation and no string hashing: words of up to 3 letters count
// straight into a flat array indexed by their code, words of 4..11 letters
// count in a small open-addressing hash table keyed by the code (the slot
// comes from one integer multiply of the code, collisions probe forward,
// and the table doubles if it ever fills past 70%). A word that reaches 20
// letters is finished natively instead: a regular expression finds its end
// in one C++ scan and the word counts in a Map by its text, which also
// covers the 12..19-letter words the integer code cannot hold. Every count
// is a full 32-bit integer, so counts past 65535 and words like
// "constructor" are exact, and no two different words ever share a key:
// the code is the word itself, not a hash of it.
//
// The best ten are then picked in one pass over the three counters with a
// tiny insertion list ordered by count descending, then word ascending.
// For a coded word the lexicographic order is the numeric order of
// code / 27^length (the word read as a base-27 fraction), so ties are
// settled without decoding; a word is only decoded to text when it enters
// the list or must be compared against a long word. The answer is written
// in one write: "<word> <count>" per line.
const fs = require('node:fs');

const POW27 = [1, 27, 729, 19683, 531441, 14348907, 387420489, 10460353203,
  282429536481, 7625597484987, 205891132094649, 5559060566555523];

function decode(code) {
  let len = 1;
  while (code >= POW27[len]) len++;
  let w = '';
  for (let p = len - 1; p >= 0; p--) {
    const d = Math.floor(code / POW27[p]);
    w += String.fromCharCode(96 + d);
    code -= d * POW27[p];
  }
  return w;
}

function solve(s) {
  let cap = 131072, mask = cap - 1, distinct = 0;
  let keys = new Float64Array(cap), counts = new Int32Array(cap);
  const small = new Int32Array(19683);
  const long = new Map();
  const nonLetter = /[^a-z]/g;
  const n = s.length;
  let code = 0, len = 0, start = 0;

  for (let i = 0; i < n; i++) {
    const v = s.charCodeAt(i) - 96;
    if (v >= 1 && v <= 26) {
      if (len === 0) start = i;
      code = code * 27 + v; // exact through 11 letters; discarded past that
      len++;
      if (len === 20) {
        nonLetter.lastIndex = i;
        const m = nonLetter.exec(s);
        const end = m ? m.index : n;
        const w = s.slice(start, end);
        long.set(w, (long.get(w) | 0) + 1);
        i = end - 1;
        code = 0; len = 0;
      }
    } else if (len > 0) {
      if (len <= 3) small[code]++;
      else if (len <= 11) {
        let slot = (Math.imul(code, 2654435761) >>> 8) & mask;
        for (;;) {
          const k = keys[slot];
          if (k === code) { counts[slot]++; break; }
          if (k === 0) {
            keys[slot] = code; counts[slot] = 1;
            if (++distinct * 10 > cap * 7) {
              const oldKeys = keys, oldCounts = counts;
              cap <<= 1; mask = cap - 1;
              keys = new Float64Array(cap); counts = new Int32Array(cap);
              for (let j = 0; j < oldKeys.length; j++) {
                const ok = oldKeys[j];
                if (ok !== 0) {
                  let s2 = (Math.imul(ok, 2654435761) >>> 8) & mask;
                  while (keys[s2] !== 0) s2 = (s2 + 1) & mask;
                  keys[s2] = ok; counts[s2] = oldCounts[j];
                }
              }
            }
            break;
          }
          slot = (slot + 1) & mask;
        }
      } else {
        const w = s.slice(start, i);
        long.set(w, (long.get(w) | 0) + 1);
      }
      code = 0; len = 0;
    }
  }
  if (len > 0) {
    if (len <= 3) small[code]++;
    else if (len <= 11) {
      let slot = (Math.imul(code, 2654435761) >>> 8) & mask;
      for (;;) {
        const k = keys[slot];
        if (k === code) { counts[slot]++; break; }
        if (k === 0) { keys[slot] = code; counts[slot] = 1; break; }
        slot = (slot + 1) & mask;
      }
    } else {
      const w = s.slice(start, n);
      long.set(w, (long.get(w) | 0) + 1);
    }
  }

  // Best ten: parallel lists, count desc then word asc.
  const tc = [], tw = [], tk = [], tl = [];
  function consider(count, codeOrWord, isLong) {
    if (tc.length === 10 && count < tc[9]) return;
    let key = 0, word = null;
    if (isLong) word = codeOrWord;
    else {
      let l = 1;
      while (codeOrWord >= POW27[l]) l++;
      key = codeOrWord / POW27[l];
    }
    // Find the insertion point, walking up while the candidate beats the
    // entry above it; reject at once if it does not beat the tenth entry.
    let pos = tc.length;
    while (pos > 0) {
      const j = pos - 1;
      if (count !== tc[j]) {
        if (count < tc[j]) break;
      } else if (!isLong && !tl[j]) {
        if (key > tk[j]) break;
      } else {
        if (word === null) word = decode(codeOrWord);
        if (word > tw[j]) break;
      }
      pos--;
    }
    if (pos === 10) return;
    if (word === null) word = decode(codeOrWord);
    tc.splice(pos, 0, count);
    tw.splice(pos, 0, word);
    tk.splice(pos, 0, key);
    tl.splice(pos, 0, isLong);
    if (tc.length > 10) { tc.length = 10; tw.length = 10; tk.length = 10; tl.length = 10; }
  }

  for (let c = 1; c < 19683; c++) {
    if (small[c] > 0 && (tc.length < 10 || small[c] >= tc[9])) consider(small[c], c, false);
  }
  for (let j = 0; j < cap; j++) {
    if (counts[j] > 0 && (tc.length < 10 || counts[j] >= tc[9])) consider(counts[j], keys[j], false);
  }
  for (const [w, c] of long) {
    if (tc.length < 10 || c >= tc[9]) consider(c, w, true);
  }

  let out = '';
  for (let j = 0; j < tc.length; j++) out += tw[j] + ' ' + tc[j] + '\n';
  return out;
}

const argIn = process.argv[2];
if (argIn) {
  const answer = solve(fs.readFileSync(argIn, 'latin1'));
  if (process.argv[3]) fs.writeFileSync(process.argv[3], answer);
  else process.stdout.write(answer);
} else {
  const inDir = process.env.MAKEFUN_INPUT_DIR || '/input';
  const outDir = process.env.MAKEFUN_OUTPUT_DIR || '/output';
  const name = fs.readdirSync(inDir).find((f) => f.endsWith('.in'));
  const answer = solve(fs.readFileSync(inDir + '/' + name, 'latin1'));
  fs.writeFileSync(outDir + '/' + name.slice(0, -3) + '.out', answer);
}
