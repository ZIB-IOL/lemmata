// A finite example of three operations. The two short input lists for the merge
// are supplied, not generated using the existence proof's asymptotic constants.
const vertices = [1, 2, 3, 4, 5, 6];
const edges = [[1, 2], [6, 2], [2, 3], [3, 4], [4, 5]];
const adjacent = (x, y) => edges.some(([a, b]) => (x === a && y === b) || (x === b && y === a));
const show = set => set.length ? `{${set.join(', ')}}` : '∅';
const bits = (n, width) => n.toString(2).padStart(width, '0');

// Enumerate exactly the legal choices, including the empty clique and stable set.
function inputs(clique) {
  const sets = [[]];
  for (const v of vertices) {
    const compatible = sets.filter(s => s.every(u => adjacent(u, v) === clique));
    sets.push(...compatible.map(s => [...s, v]));
  }
  return sets.sort((a, b) => b.length - a.length || a.join('').localeCompare(b.join('')));
}
export const cliques = inputs(true);
export const stableSets = inputs(false);

// Two public calls of width two. Each old set already has degree zero in
// its player's graph. All positive demands are one and fit in one new set
// per player. This special feature of the example is not a general rule.
function merge(candidates) {
  const x = candidates.find(v => v === 1 || v === 6);
  const y = candidates.find(v => v === 4 || v === 5);
  const rows = [
    { player: 'Alice', first: [[x, y], [2]], second: [[x], [x, y]] },
    { player: 'Bob', first: [[2, 3], [3]], second: [[2, 3], [x]] },
  ];
  for (const row of rows) {
    const sets = row.first.concat(row.second);
    row.hits = candidates.map(v => sets.filter(s => s.includes(v)).length);
    row.request = row.hits.map(j => Math.floor(j / 2));
    row.result = candidates.filter((_, i) => row.request[i] === 1);
  }
  return rows;
}

// Frames have public state only. The reader can see both inputs in the controls,
// but neither a message nor a branch consults both private sets at once.
export function trace(K, S) {
  let candidates = vertices.slice();
  const messages = [], frames = [];
  const send = (player, code, meaning) => messages.push({ player, code, meaning });
  function frame(title, text, extra = {}) {
    frames.push({ title, text, candidates, messages: messages.slice(), ...extra });
  }
  const tests = [
    { player: 'Alice', a: 1, b: 6 }, // nonadjacent: K cannot meet both
    { player: 'Bob', a: 4, b: 5 },   // adjacent: S cannot meet both
  ];
  frame('Simulate two deletions', 'The public plan drops 6, then 5. Alice must change the first deletion if 1 is absent from K. Bob must change the second if 4 is absent from S.');
  while (tests.length) {
    const pair = tests.map(({a, b}) => [a, b]);
    const position = (player, input) => tests.findIndex(t => t.player === player && !input.includes(t.a)) + 1;
    const meaning = i => i ? `change step ${i}` : 'no change';
    const a = position('Alice', K);
    send('Alice', bits(a, 2), meaning(a));
    frame('Alice sends a position', tests.length === 1
      ? 'The new run has only Bob’s test. Alice has no change to report.'
      : a ? 'Alice does not have 1. She requests that step 1 drop 1 rather than 6.'
          : 'Alice has 1. Because 1 and 6 are nonadjacent, her clique cannot contain 6.', { pair });
    const b = position('Bob', S);
    send('Bob', bits(b, 2), meaning(b));
    // Stop at the first deviation. A report about a later position is not executed.
    const change = Math.min(a || Infinity, b || Infinity);
    const drops = tests.splice(0, Math.min(change, tests.length))
      .map((t, i) => i + 1 === change ? t.a : t.b);
    candidates = candidates.filter(v => !drops.includes(v));
    const why = tests.length ? 'Alice’s earlier change ends this run. Start a fresh run for Bob’s test.'
      : b ? 'Bob lacks 4, so the last deletion removes 4 instead of 5.'
          : 'Bob has 4, so his stable set cannot contain its neighbor 5.';
    frame('Bob sends a position', `Drop ${drops.join(' and ')}. ${why}`, { dropped: drops });
  }

  const rows = merge(candidates);
  frame('Two calls, four sets per player', 'Both players see the same lists. Count each appearance of a vertex, even when a set repeats. No message is sent.', { rows, view: 'old' });
  frame('Halve each count, rounding down', 'Read each cell as old count → requested count. Each new occurrence is worth two old ones. Here one set per player meets every request: a stable set for Alice and a clique for Bob.', { rows, view: 'new' });

  for (const { player, result } of rows) {
    const alice = player === 'Alice';
    const other = alice ? 'Bob' : 'Alice';
    const input = alice ? K : S;
    const name = result.find(v => input.includes(v));
    send(player, bits(name ?? 0, 3), name ? `vertex ${name}` : 'no vertex');
    const reason = alice ? 'The vertices are nonadjacent, so K contains at most one.'
                         : 'The vertices are adjacent, so S contains at most one.';
    const subject = `${player} tests ${show(result)}`;
    if (!name) {
      candidates = candidates.filter(v => !result.includes(v));
      frame(subject, `No vertex in this set belongs to ${alice ? 'K' : 'S'}. Drop the whole set without a reply.`, { dropped: result });
      continue;
    }
    candidates = candidates.filter(v => v === name || !result.includes(v));
    frame(subject, `${reason} ${player} sends ${name}. The rest of the set can be ruled out.`, { focus: [name] });
    const yes = (alice ? S : K).includes(name);
    send(other, yes ? '1' : '0', yes ? 'yes' : 'no');
    if (yes) {
      frame(`Common vertex: ${name}`, `${other} confirms membership. The players stop immediately, even if a different set remains untested.`, { focus: [name], match: name });
      return frames;
    }
    candidates = candidates.filter(v => v !== name);
    frame(`${other} replies no`, `${name} is absent from ${alice ? 'S' : 'K'}. This rules out the last possibility in ${show(result)}.`, { dropped: [name] });
  }
  frame('Disjoint', 'Every candidate has been ruled out by at least one player. No further message is necessary.', { match: null });
  return frames;
}

const element = (tag, text, cls) => {
  const e = document.createElement(tag);
  if (text !== undefined) e.textContent = text;
  if (cls) e.className = cls;
  return e;
};

function graph(f) {
  const svg = (tag, attrs) => {
    const node = document.createElementNS('http://www.w3.org/2000/svg', tag);
    for (const [k,v] of Object.entries(attrs)) node.setAttribute(k, v);
    return node;
  };
  const g = svg('svg', { viewBox: '0 0 448 104', role: 'img', 'aria-label':
    `Edges 1–2, 6–2, 2–3, 3–4, 4–5. Candidates: ${show(f.candidates)}.` });
  const pos = [null, [38,26], [131,52], [224,52], [317,52], [410,52], [38,78]];
  for (const [a,b] of edges) {
    const [x1,y1] = pos[a], [x2,y2] = pos[b];
    const active = f.candidates.includes(a) && f.candidates.includes(b);
    g.append(svg('line', {x1,y1,x2,y2, class: active ? 'edge' : 'edge gone'}));
  }
  for (const v of vertices) {
    const [x,y] = pos[v];
    const state = f.focus?.includes(v) ? 'focus' : f.dropped?.includes(v) ? 'dropped'
      : f.candidates.includes(v) ? '' : 'gone';
    const node = svg('g', {class: state, transform:`translate(${x} ${y})`});
    node.append(svg('circle', {r:18}));
    const t = svg('text', {y:6, 'text-anchor':'middle'});
    t.textContent = v;
    node.append(t);
    if (!f.candidates.includes(v)) node.append(svg('path', {d:'M -13 13 L 13 -13'}));
    g.append(node);
  }
  return g;
}

function lists(f) {
  const table = element('table');
  const old = f.view === 'old';
  const header = element('tr');
  const cols = old ? ['Player', 'First call', 'Second call'] : ['Vertex', ...f.candidates, 'New set'];
  for (const col of cols) header.append(element('th', col));
  table.createTHead().append(header);
  const body = table.createTBody();
  for (const row of f.rows) {
    const tr = element('tr');
    tr.append(element('th', row.player, row.player));
    const data = old ? [row.first, row.second].map(sets => sets.map(show).join('  ·  '))
      : [...row.hits.map((j,i) => `${j}→${row.request[i]}`), show(row.result)];
    for (const cell of data) tr.append(element('td',cell));
    body.append(tr);
  }
  return table;
}

function render({ el }) {
  const root = element('section', undefined, 'cis-trace');
  root.setAttribute('aria-label', 'Clique versus stable set: step-by-step example');
  const controls = element('div', undefined, 'controls');
  const button = (text, fn) => {
    const b = element('button', text); b.type = 'button'; b.addEventListener('click',fn); return b;
  };
  function selector(label, choices, player) {
    const field = element('label',label,player);
    const sel = element('select');
    choices.forEach(s => sel.add(new Option(show(s), s.join(','))));
    sel.addEventListener('change',reset);
    field.append(sel); controls.append(field); return sel;
  }
  const k = selector('Alice’s clique K',cliques,'Alice');
  const s = selector('Bob’s stable set S',stableSets,'Bob');
  const examples = element('div',undefined,'examples');
  for (const [label,K,S] of [['Match','1,2','2,4'],['Disjoint','1,2','3,5'],['Restart a run','2,6','1,3,5']]) {
    examples.append(button(label,()=>{ k.value=K; s.value=S; reset(); }));
  }
  const meter = element('div',undefined,'meter');
  const board = element('div',undefined,'board');
  const status = element('div',undefined,'status');
  status.setAttribute('aria-live','polite');
  status.setAttribute('aria-atomic','true');
  const history = element('ol',undefined,'history');
  history.setAttribute('aria-label','Transcript so far');
  const nav = element('div',undefined,'nav');
  const back=button('Back',()=>{ if (i>0) { i--; draw(); } });
  const next=button('Next →',()=>{ if (i+1<frames.length) { i++; draw(); } });
  const restart=button('Start over',reset);
  const counter=element('span');
  nav.append(back, next, counter, restart);
  let frames, i;
  function reset() {
    frames=trace(cliques[k.selectedIndex],stableSets[s.selectedIndex]); i=0; draw();
  }
  function draw() {
    const f=frames[i];
    const n=f.messages.reduce((total,m)=>total+m.code.length,0);
    meter.replaceChildren(element('span', `Candidates ${show(f.candidates)}`),element('strong',`${n} bits sent`));
    board.replaceChildren(graph(f));
    const detail = element('div',undefined,'detail');
    if (f.rows) detail.append(lists(f));
    else if (f.pair) detail.textContent = f.pair.map(([a,b],j)=>`Step ${j+1}: drop ${b} unless told to drop ${a}`).join(' · ');
    status.replaceChildren(element('strong', f.title),element('p',f.text),detail);
    history.replaceChildren();
    if (!f.messages.length) history.append(element('li','No messages yet.'));
    for (const m of f.messages) {
      const li=element('li',undefined,m.player);
      li.append(element('b',m.player),element('code',m.code),document.createTextNode(m.meaning));
      history.append(li);
    }
    counter.textContent = `Step ${i+1} of ${frames.length}`;
    back.disabled = i === 0;
    next.disabled = i === frames.length-1;
  }
  root.append(controls,examples,meter,board,nav,status,history);
  el.append(root); k.value='1,2'; s.value='2,4'; reset();
  return () => root.remove();
}
export default { render };
