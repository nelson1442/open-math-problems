// Exhaustive finite check: node check-sorted-deletion.cjs
// At most eleven positions fit in eleven four-bit digits, exactly in a JS Number.
function enumerate(n) {
  const m = (n - 1) / 2;
  const weights = Array.from({ length: n }, (_, i) => 16 ** i);
  const start = weights.reduce((sum, w) => sum + (m + 1) * w, 0);
  const lastDepth = m * (m + 1) * (2 * m + 1) / 6;
  const terminals = new Set();
  const sortedTriple = new Set();
  let penultimate = 0;
  let maxInversions = 0;

  function word(positions) {
    const result = Array(n);
    positions.forEach((p, label) => {
      if (p < 1 || p > n || result[p - 1]) throw Error("Invalid terminal");
      result[p - 1] = String.fromCharCode(65 + label);
    });
    return result.join("");
  }

  let layer = new Set([start]);
  for (let depth = 0; layer.size; depth++) {
    if (depth > lastDepth) throw Error("Unexpected extra firing");
    const next = new Set();
    for (const state of layer) {
      const positions = weights.map(w => Math.floor(state / w) % 16);
      let moved = false;
      for (let a = 0; a < n; a++) {
        for (let b = a + 1; b < n; b++) {
          if (positions[a] !== positions[b]) continue;
          moved = true;
          next.add(state - weights[a] + weights[b]);
        }
      }
      if (!moved) {
        if (depth !== lastDepth) throw Error("Unexpected early terminal");
        const ending = word(positions);
        terminals.add(ending);
        let inv = 0;
        for (let i = 0; i < n; i++) {
          for (let j = i + 1; j < n; j++) inv += ending[i] > ending[j];
        }
        maxInversions = Math.max(maxInversions, inv);
      }
      if (depth === lastDepth - 1) {
        const counts = Array(16).fill(0);
        for (const p of positions) counts[p]++;
        const site = counts.indexOf(3);
        if (site < 1 || counts[site - 1] || counts[site + 1] ||
            counts.some((count, i) => i !== site && count > 1)) {
          throw Error("Invalid last triple");
        }
        penultimate++;
        positions[positions.indexOf(site)]--;
        positions[positions.lastIndexOf(site)]++;
        sortedTriple.add(word(positions));
      }
    }
    layer = next;
  }
  return { terminals, sortedTriple, penultimate, maxInversions };
}

const smaller = enumerate(9);
const larger = enumerate(11);
let failures = 0;
for (const w of larger.sortedTriple) {
  const isolated = Array(11).fill(true);
  for (let i = 0; i < 11; i++) {
    for (let j = i + 1; j < 11; j++) {
      if (w[i] > w[j]) isolated[i] = isolated[j] = false;
    }
  }
  let found = false;
  for (let i = 0; i < 11; i++) {
    for (let j = i + 1; j < 11; j++) {
      if (!isolated[i] || !isolated[j]) continue;
      const remaining = Array.from(w).filter((_, k) => k !== i && k !== j);
      const ordered = [...remaining].sort();
      const standardized = remaining.map(c =>
        String.fromCharCode(65 + ordered.indexOf(c))).join("");
      found ||= smaller.terminals.has(standardized);
    }
  }
  failures += !found;
}

const result = {
  nineTerminals: smaller.terminals.size,
  elevenTerminals: larger.terminals.size,
  elevenMaxInversions: larger.maxInversions,
  elevenPenultimate: larger.penultimate,
  elevenSortedTriple: larger.sortedTriple.size,
  deletionFailures: failures,
};
console.log(result);
if (Object.values(result).join() !== "232,819,5,1097,260,0") {
  throw Error("Unexpected enumeration result");
}
