// SPDX-License-Identifier: 0BSD
// Cross the actual JSON boundary. This runs without npm install or a web service.
const assert = require('node:assert/strict');
const {writeFileSync} = require('node:fs');
require('../docs/atlas-core.js');
require('../docs/notation-data.js');
require('../docs/notation-core.js');
const g = require('../docs/geek-notation.json');
const samples = new Set([
  '', '\\', '%', '\\%', 'x^12', 'x^{12}', 'x^ 2', 'x_i²', 'x^{y_{i+1}}z', 'a^_%}\\\r\nx',
  '\\alphaβ@\\é\\👩‍🔬\\_\\{\\}\\#\\&\\~', 'H₂O  SO₄²⁻  \\mathrm{SO}_{4}^{2-}',
  'é e\u0301 a\u200db \ufeff\u200b\t\u0000', '8️⃣2️⃣', 'x^{ % }\n y} _\t{z}',
  'क्षि தமிழ் 中文 مرحبا', '𝑥⟨𝔸⟩−-‐', '\u202eabc\u202c', '$&{}#~^^', '%a\rb\nc',
  'x'.repeat(4096), '\\'+'a'.repeat(4095), '{'.repeat(2048)+'}'.repeat(2048),
  Object.keys(NotationData.scripts).join('')
]);
for (const r of g.entries) {
  for (const s of [r.glyph,r.upper,r.latex,...r.aliases,...r.examples]) samples.add(s);
}
for (const r of g.equations) {
  samples.add(r.latex);
  for (const p of r.parts) samples.add(p.latex);
}
for (const k of g.keyboards) for (const s of k.keys) samples.add(s);
for (const r of g.notation) for (const s of [r.glyph,r.latex,r.lean]) samples.add(s);
// Probe both sides of every table boundary, including supplementary planes.
for (const ranges of Object.values(NotationData.ranges)) {
  for (const [a,b] of ranges) samples.add([a-1,a,b,b+1].filter(Atlas.scalar).map(n=>String.fromCodePoint(n)).join(''));
}
const cases = [];
for (const s of samples) for (const mode of ['text','latex']) cases.push([true,Notation.scan(s,mode).certificate]);
const good = Notation.scan('\\alpha^{x_i}²', 'latex').certificate;
const bad = f => {
  const t = JSON.parse(JSON.stringify(good));
  f(t);
  assert.notDeepEqual(t, good);
  cases.push([false,t]);
};
bad(t=>t.ids[0]++);
bad(t=>t.ids.splice(0,1,...Array.from("\\alpha",c=>c.codePointAt(0))));
bad(t=>t.ids.push(0xd800));
bad(t=>delete t.ids);
bad(t=>t.mode='text');
bad(t=>t.mode='tex');
bad(t=>t.schema='TokenLib.Notation.2');
bad(t=>t.source+=' ');
bad(t=>t.tokens.pop());
bad(t=>t.tokens.push(['scalar','',12,12,12,12,0,'']));
bad(t=>t.tokens[0].push(123));
bad(t=>t.tokens.reverse());
bad(t=>t.tokens.splice(0,1,['controlWord','\\alph',0,5,0,5,0,''],['scalar','a',5,6,5,6,0,'']));
for (const [i, row] of good.tokens.entries()) {
  for (const [j,x] of row.entries()) bad(t=>{
    t.tokens[i][j] = j===0 ? (x==='scalar'?'space':'scalar') : j===1 ? x+'!' :
      j===7 ? (x==='sub'?'sup':'sub') : x+1;
  });
}
console.log('Browser certificates:', samples.size * 2, 'negative controls:', cases.length - samples.size * 2);
writeFileSync(process.argv[2],JSON.stringify(cases));
