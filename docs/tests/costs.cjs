// SPDX-License-Identifier: 0BSD
const {test}=require('node:test');
const assert=require('node:assert/strict');
const {createHash}=require('node:crypto');
const {readFileSync}=require('node:fs');
const data=require('../data/costs.json');
const ucd=require('../data/unicode.json');
const manifest=require('../data/tokenizers.json');
const map=readFileSync(require.resolve('../data/costs.bin'));

test('all scalar pairs match the independently reproduced packed table',()=>{
  assert.equal(data.version,ucd.version);
  assert.deepEqual(data.names,['o200k_base','cl100k_base']);
  assert.equal(map.length,0x110000);
  assert.equal(createHash('sha256').update(map).digest('hex'),data.sha256);
  // Reproduced using scripts/replay_costs.py with Python tiktoken 0.12.0.
  assert.equal(data.sha256,'e0917379bef734c1e7506f4922115c21dab0c37ee3b6c475c61691ab6e2ef245');
  const hist=[Array(5).fill(0),Array(5).fill(0)];
  const reverse=[];
  let both=0;
  for(let cp=0;cp<map.length;cp++){
    const code=map[cp];
    if(cp>=0xd800&&cp<=0xdfff){ assert.equal(code,0); continue; }
    const a=code>>4,b=code&15;
    if(a<1||b<1||a>4||b>4)assert.fail('Invalid lengths at '+cp);
    hist[0][a]++;
    hist[1][b]++;
    if(b===1 && a>1) reverse.push(String.fromCodePoint(cp));
    if(a===1 && b===1) both++;
  }
  assert.deepEqual(reverse,['₀','₁','⟩']);
  assert.equal(both,1353);
  assert.deepEqual(hist,[[0,5264,33266,89232,984302],[0,1356,22464,80568,1007676]]);
  for(const [i,name] of data.names.entries()){
    const audit=data.audits[name],cfg=manifest.encodings[name];
    assert.equal(audit.ordinary,cfg.ordinary);
    assert.equal(audit.rankFileSHA256,cfg.rankFileSHA256);
    assert.equal(audit.invalidByte,128);
    assert.deepEqual(audit.histogram,hist[i]);
    assert.deepEqual(audit.unreachable,[]);
    assert.equal(audit.decodable,hist[i][1]);
    const splits=hist[i].slice(2).reduce((a,b)=>a+b);
    assert(ucd.stats.scalars+audit.invalidByte<=splits+audit.ordinary);
  }
});

test('emoji sequence costs retain exact counts beyond the scalar range',()=>{
  assert.equal(data.emoji.length,ucd.emoji.length);
  const index=ucd.emoji.findIndex(([s])=>s==='👩‍🔬');
  assert.deepEqual(data.emoji[index],[5,8]);
  for(const [a,b] of data.emoji) assert(a>=1 && b>=1);
  assert.equal(data.emoji.filter(([x])=>x===1).length,25);
  assert.equal(data.emoji.filter(([,y])=>y===1).length,0);
  assert.equal(data.emoji.filter(([x,y])=>x>=10 && y>=10).length,490);
  assert.equal(Math.max(...data.emoji.map(([x])=>x)),26);
  assert.equal(Math.max(...data.emoji.map(([,y])=>y)),23);
});
