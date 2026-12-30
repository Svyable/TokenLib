// SPDX-License-Identifier: 0BSD
"use strict";
const assert = require("node:assert/strict");
const {examples, solve, count} = require("../query.js");

// Reference oracle enumerates positions, worlds and observational equivalence
// classes directly. It never uses the width formula or the DP for its totals.
function subsets(word) {
  let words = [""];
  for (const c of word) words = words.concat(words.map(w => w + c));
  return words;
}
function words(n) {
  let layer = [""], all = [""];
  for (let i = 0; i < n; i++) {
    layer = layer.flatMap(w => [w+"A", w+"B"]);
    all.push(...layer);
  }
  return all;
}
let pairs = 0;
for (const word of words(8)) {
  const expected = new Map();
  for (const s of subsets(word)) expected.set(s, (expected.get(s) || 0n) + 1n);
  for (const key of words(5)) {
    assert.equal(count(word,key), expected.get(key) || 0n);
    pairs++;
  }
}
assert.equal(count("A".repeat(100),"A".repeat(50)), 100891344545564193334812497256n);
assert.equal(count("ABAB", "AB"), 3n);
assert.equal(count("ABAB", "BA"), 1n);
const shared = solve(examples.shared);
assert.deepEqual(shared.selected(shared.best.mask), ["B"]);
assert.deepEqual(shared.frontier.map(x=>x.radius), [9n,5n,2n,0n]);
assert.equal(solve(examples.priced).best.radius, 8n);
assert.equal(solve(examples.large).best.radius, 606298174300842802539010n);
const negative = solve({targets:"A", budget:0, rows:[["A","-2","-1","1","-1"]]});
assert.equal(negative.outcomes[0].estimate, -2n);
for (const bad of [
  {budget: -1}, {budget: "1e3"}, {budget: "1.5"}, {targets:"A,,B"},
  {targets:"a"}, {targets:"A".repeat(129)}, {targets:"A,A,A,A,A,A,A"},
  {rows:[["A","1","0","1","1"]]}, {rows:[["B","1","2","1","0"]]},
  {rows:[["B","1","2","0","1"]]}, {rows:Array(2).fill(["A","1","1","1","1"])},
  {rows:[]}, {rows:Array(13).fill(["A","1","1","1","1"])}
]) assert.throws(()=>solve({...examples.shared,...bad}));

function oracle(rows, targets) {
  let worlds = [[]];
  for (const [,lo,hi] of rows) {
    worlds = worlds.flatMap(w =>
      Array.from({length:Number(hi)-Number(lo)+1}, (_,i)=>[...w,Number(lo)+i]));
  }
  const keys = rows.map(([k])=>k === "∅" ? "" : k);
  const outputs = worlds.map(w => targets.map(word =>
    subsets(word).reduce((a,s)=>a + (w[keys.indexOf(s)] ?? 0),0)));
  const plans = [];
  for (let mask=0; mask<2**keys.length; mask++) {
    const read = i => mask & (1<<i);
    const cost = rows.reduce((a,r,i)=>a+(read(i) ? Number(r[3]) : 0),0);
    const groups = new Map();
    worlds.forEach((w,i)=>{
      const signature = w.filter((_,j)=>read(j)).join(",");
      if (!groups.has(signature)) groups.set(signature,[]);
      groups.get(signature).push(outputs[i]);
    });
    let radius = 0;
    for (const group of groups.values()) {
      targets.forEach((_,j)=>{
        const values = group.map(out=>out[j]);
        let best = Infinity;
        for (let z=Math.min(...values);z<=Math.max(...values);z++)
          best = Math.min(best, Math.max(...values.map(a=>Math.abs(a-z))));
        radius = Math.max(radius,best);
      });
    }
    plans.push({cost,mask,radius:BigInt(radius)});
  }
  return plans.sort((a,b)=>Number(a.radius-b.radius)||a.cost-b.cost||a.mask-b.mask);
}

let comparisons = 0;
const keys = ["∅","A","B","AB"];
const pool = words(4);
for (let n=0; n<81; n++) {
  const rows = keys.map((key,i)=>{
    const lo = ((n+i)%5)-3, hi = lo+Math.floor(n/3**i)%3;
    return [key,lo,hi,1+((n+i)%3),n%2 ? lo : hi].map(String);
  });
  const targets = [pool[(n*3)%pool.length],pool[(n*7+2)%pool.length],"ABA"];
  const plans = oracle(rows, targets);
  for (let budget=0; budget<=10; budget++) {
    const input = {targets:targets.map(w=>w||"∅").join(","),rows,budget};
    const result = solve(input);
    assert.deepEqual(result.best,plans.find(p=>p.cost<=budget));
    for (const r of result.outcomes) {
      assert(r.estimate - r.radius <= r.lo && r.estimate + r.radius >= r.hi);
      assert(r.radius <= result.best.radius);
    }
    comparisons++;
  }
}
console.log("Query Lab passed",pairs,"embedding checks and",comparisons,"priced plan checks.");

const {locate} = require("../query.js");
let heights = 0;
for (let d = 1; d <= 12; d++) {
  for (let m=0n; m<(1n<<BigInt(d)); m++) {
    const {n, steps, value} = locate(d,String(m));
    assert.equal(value,m);
    assert.equal(steps.length,d);
    let possible = n+1n;
    for (const {key,bit,lo,hi} of steps) {
      assert(key>=0n && key<n);
      assert.equal(bit,key<m);
      assert(lo<=m && m<=hi);
      possible /= 2n;
      assert.equal(hi-lo+1n,possible);
    }
    heights++;
  }
}
assert.deepEqual(locate(3,"5").steps.map(s=>s.key),[3n,5n,4n]);
assert.equal(locate(60,"1152921504606846975").value,1152921504606846975n);
assert.throws(()=>locate(60,"1152921504606846976"));
assert.throws(()=>locate(1,"-1"));
console.log("Checked all",heights,"cutoffs through depth 12 and the 60-bit endpoint.");

const {receipt} = require("../query.js");
for (const fixture of Object.values(examples)) {
  const r = JSON.parse(receipt(fixture));
  for (const [j,out] of r.outcomes.entries()) {
    for (const [side,endpoint] of [["lowerCompletion","lo"],["upperCompletion","hi"]]) {
      const total = r[side].reduce((a,[,v],i) =>
        a + BigInt(r.copiesByTargetAndRow[j][i])*BigInt(v), 0n);
      assert.equal(String(total),out[endpoint]);
    }
  }
}

// Maximum supported word length, six simultaneous requests, all 4,096 plans.
// Signed extremes force exact arithmetic well above the safe integer range.
const stress = {
  targets:["A".repeat(128),"BA".repeat(64),"AB".repeat(64),"ABB".repeat(42),"A","∅"].join(","),
  budget:253,
  rows:Array.from({length:12},(_,i)=>[
    "A".repeat(i*6)||"∅","-999999999999999","999999999999999",String(50-i),"0"
  ])
};
const report = JSON.parse(receipt(stress));
assert.equal(report.plans,4096);
assert.equal(report.outcomes.length,6);
assert(report.cost<=report.budget);
for (const [i,r] of report.outcomes.entries()) {
  for (const [k,l] of [["lowerCompletion","lo"],["upperCompletion","hi"]]) {
    const total = report[k].reduce((a,[,v],j)=>a+BigInt(v)*BigInt(report.copiesByTargetAndRow[i][j]),0n);
    assert.equal(total,BigInt(r[l]));
  }
}
