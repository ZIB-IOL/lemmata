// Literal points of the paper's arithmetic family (items (i)–(vi)).
// Compare a handful of forward candidates, never enumerate runs or query a server.
const PARAMETERS = [12, 13, 16];
const fmt = new Intl.NumberFormat("en-US");

function pop32(x) {
  let count = 0;
  for (; x; x &= x - 1) count++;
  return count;
}

function popBig(x) {
  let count = 0;
  for (; x; x &= x - 1n) count++;
  return count;
}

function isPrime(p) {
  for (let d = 2; d * d <= p; d++) if (p % d === 0) return false;
  return p >= 2;
}

export function family(m) {
  if (!PARAMETERS.includes(m)) throw new RangeError("Choose m = 12, 13, or 16");
  const width = 15 * m * m;
  const span = 3 * m;
  const stages = 2 * width - 1;
  let prime = Math.floor(Math.sqrt(width)) + 1;
  while (!isPrime(prime)) prime++;
  return {
    m, width, span, stages, prime,
    block: 2 ** Math.ceil(Math.log2(prime)),
    dimension: 90 * m * m + Math.floor(Math.log2(m)) + 1,
    longest: stages * span,
    shortest: stages * Math.ceil(span / 2),
  };
}

function cutoff(m, t) {
  return t * (2 * m + t) + pop32(m) - pop32(4 * m - t);
}

// The two bits of a code pair, packed in one byte. The coefficient is zero
// on both bits; their role is to charge Hamming distance, not objective gain.
function codePair(f, stage, j) {
  const i = Math.floor(stage / 2);
  const a = Math.floor(i / f.prime);
  const b = i % f.prime;
  const residue = (a + b * Math.floor(j / f.block)) % f.prime;
  const e = pop32(residue & j) % 2;
  return (e ^ (stage % 2)) + 2 * e;
}

function point(f, stage, offset) {
  if (!Number.isInteger(stage) || stage < 0 || stage >= f.stages ||
      !Number.isInteger(offset) || offset < 0 || offset > f.span) {
    throw new RangeError("Not a point in the arithmetic family");
  }
  const splice = cutoff(f.m, offset);
  const code = Uint8Array.from({ length: f.width }, (_, j) => codePair(f, stage + Number(j < splice), j));
  return { stage, offset, splice, code, clock: 4 * f.m - offset };
}

function fraction(n, d) {
  let a = n < 0n ? -n : n;
  let b = d;
  while (b) [a, b] = [b, a % b];
  return { n: n / a, d: d / a };
}

const fractionLabel = ({ n, d }) => d === 1n ? `${n}` : `${n}/${d}`;

function compare(f, from, stage, offset, title) {
  const to = point(f, stage, offset);
  let code = 0;
  for (let j = 0; j < f.width; j++) code += pop32(from.code[j] ^ to.code[j]);
  // The target tail is shifted two bits lower per later stage. Using a
  // common power of two preserves both the gain and the XOR distance exactly.
  const shift = BigInt(2 * (stage - from.stage));
  const oldClock = BigInt(from.clock) << shift;
  const newClock = BigInt(to.clock);
  const clock = popBig(oldClock ^ newClock);
  const length = code + clock;
  const gain = fraction(oldClock - newClock, 1n << shift);
  const referenceLength = BigInt(2 * f.m + 3 + 2 * from.offset);
  const relative = fraction(gain.n * referenceLength, gain.d * BigInt(length));
  return { title, stage, offset, index: f.span * stage + offset, code, clock, length, gain, relative,
    winner: relative.n === relative.d };
}

export function snapshot(f, stage, offset) {
  const from = point(f, stage, offset);
  const candidates = [];
  const add = (s, t, title) => candidates.push(compare(f, from, s, t, title));
  if (offset < f.span) {
    for (let h = 1; h <= Math.min(3, f.span - offset); h++) {
      add(stage, offset + h, h === 1 ? "Next point (+1)" : `Within stage (+${h})`);
    }
    if (offset + 3 < f.span) add(stage, f.span, "Stage endpoint");
    if (stage + 1 < f.stages) add(stage + 1, 1, "Past endpoint");
    if (stage + 2 < f.stages) add(stage + 2, 1, "Two stages ahead");
  }
  return { splice: from.splice, clock: from.clock, candidates };
}

function rail(f, visits) {
  const t = visits.at(-1);
  const x = i => 22 + 596 * i / f.span;
  const arcs = [1, 2].filter(h => t + h <= f.span).map(h =>
    `<path class="mra-arc${h === 2 ? " mra-arc-tie" : ""}" d="M ${x(t)} 51 Q ${(x(t) + x(t + h)) / 2} ${46 - h * 29} ${x(t + h)} 51"/>`).join("");
  const nodes = Array.from({ length: f.span + 1 }, (_, i) => {
    const kind = i === t ? "mra-now" : visits.includes(i) ? "mra-seen" : "mra-point";
    return i === f.span ? `<rect class="${kind} mra-end" x="${x(i) - 5}" y="46" width="10" height="10" rx="1"/>` :
      `<circle class="${kind}" cx="${x(i)}" cy="51" r="${i === t ? 5 : 2.7}"/>`;
  }).join("");
  return `<svg viewBox="0 0 640 60" role="img" aria-label="Current offset ${t} of ${f.span}; arcs mark maximizing moves">
    <line class="mra-track" x1="22" y1="51" x2="618" y2="51"/>
    ${arcs}${nodes}
  </svg><div class="mra-rail-labels" aria-hidden="true"><span>stage start</span><span>stage endpoint</span></div>`;
}

export function render({ model, el }) {
  const root = document.createElement("section");
  root.className = "lemmata-mra";
  root.setAttribute("aria-label", "Maximum-ratio augmentation lower-bound stage explorer");
  root.innerHTML = `
    <div class="mra-controls">
      <label>Parameter m <select data-m><option>12</option><option>13</option><option>16</option></select></label>
      <label>Stage <input data-stage type="number" min="1" step="1"/> <span data-stage-limit></span></label>
    </div>
    <dl class="mra-summary">
      <div><dt>Dimension</dt><dd data-dimension></dd></div>
      <div><dt>Stages</dt><dd data-stages></dd></div>
      <div><dt>Listed run</dt><dd data-long></dd></div>
      <div><dt>Shortest exact run</dt><dd data-short></dd></div>
    </dl>
    <div data-rail></div>
    <p class="mra-status" data-status aria-live="polite"></p>
    <div class="mra-controls">
      <button type="button" data-action="step">Take +1</button>
      <button type="button" data-action="tie">Take +2 (tie)</button>
      <button type="button" data-action="undo">Undo</button>
      <button type="button" data-action="reset">Reset stage</button>
      <button type="button" data-action="long">Finish with +1</button>
      <button type="button" data-action="short">Finish using ties</button>
      <button type="button" data-action="next">Next stage</button>
    </div>
    <p class="mra-splice-label"><span data-splice-label></span> <span>One-step gain in this stage: G = 4<sup data-exponent></sup>.</span></p>
    <div class="mra-splice" aria-hidden="true"><div data-splice></div></div>
    <div class="mra-table" data-table>
      <table>
        <caption>Selected actual competitors. G is the gain of one listed step in this stage.</caption>
        <thead><tr><th scope="col">Candidate</th><th scope="col">Gain / G</th><th scope="col">Hamming distance</th><th scope="col">Ratio / one-step ratio</th></tr></thead>
        <tbody data-rows></tbody>
      </table>
    </div>`;
  // Styles must live beside the widget: MyST may put el in a shadow root.
  const style = document.createElement("style");
  style.textContent = styles;
  el.replaceChildren(style, root);
  const get = name => root.querySelector(`[data-${name}]`);
  const btn = name => root.querySelector(`[data-action="${name}"]`);
  const text = (name, value) => { get(name).textContent = value; };
  const initialM = Number(model.get("m"));
  let f = family(PARAMETERS.includes(initialM) ? initialM : PARAMETERS[0]);
  let stage = 0;
  let visits = [0];

  function draw() {
    const t = visits.at(-1);
    const count = visits.length - 1;
    const finished = t === f.span;
    const terminal = finished && stage === f.stages - 1;
    const state = snapshot(f, stage, t);
    get("m").value = String(f.m);
    get("stage").max = String(f.stages);
    get("stage").value = String(stage + 1);
    text("stage-limit", `of ${fmt.format(f.stages)}`);
    text("dimension", fmt.format(f.dimension));
    text("stages", fmt.format(f.stages));
    text("long", `${fmt.format(f.longest)} moves`);
    text("short", `${fmt.format(f.shortest)} moves`);
    get("rail").innerHTML = rail(f, visits);
    text("status", terminal ? `Global optimum reached. This stage: ${count} moves.` : finished ?
      `Stage endpoint reached in ${count} moves. Continue to the next stage from this same point.` :
      `Offset ${t} of ${f.span}. ${count} moves so far in this stage. ${t + 2 <= f.span ? "Both highlighted moves tie." : "Only +1 reaches the endpoint; no move can skip it."}`);
    text("splice-label", `Code block: ${fmt.format(state.splice)} of ${fmt.format(f.width)} pairs spliced. Counter digits encode ${state.clock}.`);
    text("exponent", fmt.format(f.stages - stage));
    get("splice").style.width = `${100 * state.splice / f.width}%`;
    btn("step").disabled = finished;
    btn("tie").disabled = t + 2 > f.span;
    btn("undo").disabled = count === 0;
    btn("reset").disabled = count === 0;
    btn("long").disabled = finished;
    btn("short").disabled = finished;
    btn("next").disabled = !finished || terminal;
    get("table").hidden = finished;
    const tbody = get("rows");
    tbody.replaceChildren();
    for (const row of state.candidates) {
      const tr = document.createElement("tr");
      tr.classList.toggle("mra-winner", row.winner);
      tr.setAttribute("data-winner", String(row.winner));
      const values = [row.title, fractionLabel(row.gain), `${fmt.format(row.length)} (${fmt.format(row.code)} code + ${row.clock} counter)`,
        `${fractionLabel(row.relative)}${row.winner ? " · maximizing" : " · lower"}`];
      values.forEach((value, i) => {
        const cell = document.createElement(i === 0 ? "th" : "td");
        if (i === 0) cell.scope = "row";
        cell.textContent = value;
        tr.append(cell);
      });
      tbody.append(tr);
    }
  }

  function reset() { visits = [0]; draw(); }
  function take(h) {
    const t = visits.at(-1);
    if (t + h <= f.span) visits.push(t + h);
    draw();
  }
  function finish(stride) {
    while (visits.at(-1) < f.span) visits.push(Math.min(f.span, visits.at(-1) + stride));
    draw();
  }

  get("m").onchange = e => {
    f = family(Number(e.target.value)); stage = 0; reset();
  };
  get("stage").onchange = e => {
    const n = Math.trunc(e.target.valueAsNumber);
    stage = Number.isFinite(n) ? Math.min(f.stages, Math.max(1, n)) - 1 : stage;
    reset();
  };
  btn("step").onclick = () => take(1);
  btn("tie").onclick = () => take(2);
  btn("undo").onclick = () => { if (visits.length > 1) visits.pop(); draw(); };
  btn("reset").onclick = reset;
  btn("long").onclick = () => finish(1);
  btn("short").onclick = () => finish(2);
  btn("next").onclick = () => { if (visits.at(-1) === f.span && stage + 1 < f.stages) { stage++; reset(); } };
  draw();
  return () => { root.remove(); style.remove(); };
}

const styles = `
.lemmata-mra {
  --mra-line: #8885;
  --mra-winner: #007683;
  --mra-tint: #00849315;
  border: 1px solid var(--mra-line);
  border-radius: 0.6rem;
  padding: clamp(0.65rem, 3vw, 1.2rem);
  font-variant-numeric: tabular-nums;
  line-height: 1.45;
  min-width: 0;
}
.dark .lemmata-mra { --mra-winner: #70d8dc; --mra-tint: #65d8dc25; }
:host-context(.dark) .lemmata-mra { --mra-winner: #70d8dc; --mra-tint: #65d8dc25; }
.lemmata-mra .mra-controls { display: flex; flex-wrap: wrap; align-items: center; gap: 0.45rem 0.65rem; }
.lemmata-mra .mra-controls label { display: inline-flex; gap: 0.35rem; align-items: center; }
.lemmata-mra button, .lemmata-mra input, .lemmata-mra select {
  background: transparent;
  border: 1px solid var(--mra-line);
  border-radius: 0.35rem;
  color: inherit;
  font: inherit;
  padding: 0.24rem 0.5rem;
}
.lemmata-mra input { width: 5.2rem; }
.lemmata-mra button:not(:disabled) { cursor: pointer; }
.lemmata-mra button:disabled { opacity: 0.5; }
.lemmata-mra button:focus-visible, .lemmata-mra input:focus-visible, .lemmata-mra select:focus-visible {
  outline: 2px solid currentColor;
  outline-offset: 2px;
}
.lemmata-mra button[data-action="step"], .lemmata-mra button[data-action="tie"] {
  background: var(--mra-tint);
  border-color: var(--mra-winner);
  font-weight: 600;
}
.lemmata-mra .mra-summary {
  display: grid;
  grid-template-columns: repeat(auto-fit, minmax(8.5rem, 1fr));
  gap: 0.5rem;
  margin: 0.65rem 0 0.2rem;
}
.lemmata-mra .mra-summary div { padding: 0.4rem 0.65rem; border: 1px solid var(--mra-line); border-radius: 0.35rem; }
.lemmata-mra .mra-summary dt { font-size: 0.84em; }
.lemmata-mra .mra-summary dd { margin: 0.09rem 0 0; font-size: 1.04em; font-weight: 650; }
.lemmata-mra svg { display: block; width: 100%; height: auto; margin: 0.2rem 0 0; max-height: 6rem; }
.lemmata-mra .mra-rail-labels { display: flex; justify-content: space-between; margin-inline: 3%; font-size: 0.8em; }
.lemmata-mra .mra-track { stroke: currentColor; opacity: 0.32; stroke-width: 1.5; }
.lemmata-mra .mra-arc { fill: none; stroke: var(--mra-winner); stroke-width: 2.5; }
.lemmata-mra .mra-arc-tie { stroke-dasharray: 4 2; }
.lemmata-mra .mra-point, .lemmata-mra .mra-end { fill: currentColor; opacity: 0.38; }
.lemmata-mra .mra-seen { fill: var(--mra-winner); opacity: 0.82; }
.lemmata-mra .mra-now { fill: var(--mra-winner); stroke: currentColor; stroke-width: 2; opacity: 1; }
.lemmata-mra .mra-status { margin: 0.2rem 0 0.45rem; font-weight: 600; }
.lemmata-mra .mra-splice-label { margin: 0.7rem 0 0.2rem; font-size: 0.9em; }
.lemmata-mra .mra-splice { height: 0.4rem; border-radius: 5px; background: var(--mra-line); overflow: hidden; }
.lemmata-mra .mra-splice div { height: 100%; background: var(--mra-winner); }
.lemmata-mra .mra-table { overflow-x: auto; }
.lemmata-mra table { width: 100%; border-collapse: collapse; margin: 0.55rem 0 0; font-size: 0.88em; }
.lemmata-mra caption { text-align: left; padding: 0.2rem 0; }
.lemmata-mra td, .lemmata-mra th { padding: 0.23rem 0.4rem; border-bottom: 1px solid var(--mra-line); text-align: left; }
.lemmata-mra tbody th { font-weight: 550; }
.lemmata-mra .mra-winner { background: var(--mra-tint); }
.lemmata-mra .mra-winner td:last-child { font-weight: 650; }
@media (max-width: 530px) {
  .lemmata-mra th, .lemmata-mra td { padding-inline: 0.22rem; }
}
`;

export default { render };
