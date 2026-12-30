// SPDX-License-Identifier: 0BSD
// Exact coefficient queries on independent integer intervals.
(function () {
  "use strict";
  const examples = {
    shared: {
      targets: "AA, AB", budget: 1,
      rows: [["A","0","5","1","4"], ["B","0","8","1","3"], ["AB","0","4","1","1"]]
    },
    priced: {
      targets: "ABC, BAC, CAB", budget: 3,
      rows: [["∅","-3","-3","1","-3"], ["A","0","9","3","6"], ["B","-4","4","2","0"],
        ["C","-2","4","1","3"], ["AB","-2","1","1","-1"], ["BA","-5","2","2","0"]]
    },
    large: {
      targets: "A".repeat(100), budget: 1,
      rows: [["A","0","5","1","3"], ["A".repeat(25),"-2","3","1","2"],
        ["A".repeat(50),"0","1","1","1"]]
    }
  };

  // The state at i counts embeddings of the first i symbols. Walk backwards
  // so a single input occurrence cannot fill more than one position.
  function count(word, key) {
    const ways = Array(key.length + 1).fill(0n);
    ways[0] = 1n;
    for (const c of word) {
      for (let i = key.length; i > 0; --i) {
        if (key[i - 1] === c) ways[i] += ways[i - 1];
      }
    }
    return ways[key.length];
  }

  function symbol(raw) {
    const word = raw.trim();
    if (word === "∅") return "";
    if (!/^[A-Z]{1,128}$/.test(word)) throw Error("Use 1–128 capital letters per word or ∅ for the empty word.");
    return word;
  }
  function integer(raw) {
    if (!/^-?\d{1,15}$/.test(raw.trim())) throw Error("Use whole numbers with at most 15 digits.");
    return BigInt(raw.trim());
  }
  function parse({targets, rows, budget}) {
    const words = targets.split(",").map(symbol);
    if (words.length > 6) throw Error("Provide at most six target words.");
    if (rows.length < 1 || rows.length > 12) throw Error("Provide 1–12 keys.");
    const keys = new Set();
    const coeff = rows.map(([raw, l, h, c, a]) => {
      const key = symbol(raw);
      if (keys.has(key)) throw Error("Each key must appear only once.");
      keys.add(key);
      const [lo, hi, cost, reply] = [l,h,c,a].map(integer);
      if (lo > hi) throw Error("Lower bounds must be at most upper bounds.");
      if (reply < lo || reply > hi) throw Error("Keep each example reply inside its interval.");
      if (cost < 1n || cost > 50n) throw Error("Each query price must be 1–50.");
      return {key, lo, hi, price: Number(cost), reply};
    });
    const limit = integer(String(budget));
    if (limit < 0n || limit > 600n) throw Error("Choose a budget from 0 to 600.");
    return {words, coeff, budget: Number(limit)};
  }

  function solve(input) {
    const {words, coeff, budget} = parse(input);
    const counts = words.map(word => coeff.map(row => count(word, row.key)));
    const widths = counts.map(row => row.map((n, i) => n * (coeff[i].hi - coeff[i].lo)));
    const plans = 1 << coeff.length;
    const byCost = new Map();
    for (let mask = 0; mask < plans; ++mask) {
      let cost = 0;
      const residual = words.map(() => 0n);
      for (let i = 0; i < coeff.length; ++i) {
        if (mask & (1 << i)) cost += coeff[i].price;
        else for (let j = 0; j < words.length; ++j) residual[j] += widths[j][i];
      }
      const worst = residual.reduce((a,b) => a > b ? a : b);
      const radius = (worst + 1n) / 2n;
      const prev = byCost.get(cost);
      if (!prev || radius < prev.radius) byCost.set(cost, {cost, radius, mask});
    }
    const frontier = [];
    for (const p of Array.from(byCost.values()).sort((a,b) => a.cost - b.cost)) {
      if (!frontier.length || p.radius < frontier.at(-1).radius) frontier.push(p);
    }
    const best = frontier.filter(p => p.cost <= budget).at(-1);
    const selected = mask => coeff.filter((_,i) => mask & (1 << i)).map(c => c.key || "∅");
    const outcomes = words.map((word,j) => {
      let lo = 0n, hi = 0n;
      coeff.forEach(({reply, lo:l, hi:h},i) => {
        const n = counts[j][i];
        const read = best.mask & (1 << i);
        lo += n * (read ? reply : l);
        hi += n * (read ? reply : h);
      });
      return {word, lo, hi, estimate: lo + (hi - lo) / 2n, radius: (hi - lo + 1n) / 2n};
    });
    return {best, budget, coeff, plans, frontier, counts, outcomes, selected};
  }
  function receipt(input) {
    const {best, budget, coeff, counts, outcomes, selected, plans, frontier} = solve(input);
    const fixed = i => Boolean(best.mask & (1 << i));
    const table = side => coeff.map((c,i)=>[c.key || "∅", fixed(i) ? c.reply : c[side]]);
    const report = {
      schema:"TokenLib.QueryLab.1",
      scope:"Independent integer intervals. Unlisted keys vanish. Exact browser calculation.",
      input, budget, plans, queries:selected(best.mask), cost:best.cost, radius:best.radius,
      copiesByTargetAndRow:counts, outcomes,
      lowerCompletion:table("lo"), upperCompletion:table("hi"),
      frontier:frontier.map(p=>({cost:p.cost, radius:p.radius, queries:selected(p.mask)}))
    };
    return JSON.stringify(report, (_,v)=> typeof v === "bigint" ? String(v) : v, 2);
  }

  function locate(depth, raw) {
    if (!Number.isInteger(depth) || depth < 1 || depth > 60) throw Error("Select a depth from 1 to 60.");
    const n = (1n << BigInt(depth)) - 1n;
    if (!/^\d{1,19}$/.test(raw.trim()) || BigInt(raw) > n) throw Error("Use a whole cutoff from 0 to " + n + ".");
    const m = BigInt(raw);
    const steps = [];
    let lo = 0n, hi = n;
    while (lo < hi) {
      const key = (lo + hi) / 2n;
      const bit = key < m;
      if (bit) lo = key + 1n;
      else hi = key;
      steps.push({key, bit, lo, hi});
    }
    return {n, steps, value:lo};
  }
  if (typeof module !== "undefined" && module.exports) module.exports = {examples, count, solve, locate, receipt};
  if (typeof document === "undefined") return;

  const $ = id => document.getElementById(id);
  const el = (tag, text) => {
    const node = document.createElement(tag);
    if (text !== undefined) node.textContent = String(text);
    return node;
  };
  const fields = ["Key", "Low", "High", "Price", "Reply"];
  function renumber() {
    Array.from($("rows").children).forEach((row, j) => {
      row.querySelectorAll("input").forEach((input, i) => input.setAttribute("aria-label", fields[i] + " row " + (j + 1)));
      row.querySelector("button").setAttribute("aria-label", "Remove row " + (j + 1));
      row.querySelector("button").disabled = $("rows").children.length === 1;
    });
    $("add").disabled = $("rows").children.length >= 12;
  }
  function addRow(values) {
    const row = el("div");
    row.className = "inputRow";
    values.forEach((value,i) => {
      const label = el("label", fields[i]);
      const input = el("input");
      input.value = value;
      if (i === 3) input.inputMode = "numeric";
      input.spellcheck = false;
      label.append(input);
      row.append(label);
    });
    const remove = el("button", "×");
    remove.addEventListener("click", () => {
      const next = row.nextElementSibling || row.previousElementSibling;
      row.remove();
      renumber();
      next.querySelector("input").focus();
      render();
    });
    row.append(remove);
    $("rows").append(row);
    renumber();
    return row;
  }
  const snapshot = () => ({
    targets: $("targets").value, budget: $("budget").value,
    rows: Array.from($("rows").children, r => Array.from(r.querySelectorAll("input"), i => i.value))
  });
  const planLabel = keys => keys.length ? keys.join(" + ") : "No query";
  const named = (tag, cls, value) => {
    const n = el(tag, value);
    n.className = cls;
    return n;
  };
  function render() {
    $("results").hidden = true;
    $("message").textContent = "";
    let result;
    try { result = solve(snapshot()); }
    catch (err) { $("message").textContent = err.message; return; }
    const {best, budget, coeff, plans, frontier, counts, outcomes, selected} = result;
    $("radius").textContent = "±" + best.radius;
    $("choice").textContent = planLabel(selected(best.mask));
    $("price").textContent = "Spend " + best.cost + " of " + budget + " · " + plans.toLocaleString("en-US") + " plans checked";
    $("outcomes").replaceChildren(...outcomes.map(({word,lo,hi,estimate,radius}) => {
      const card = el("div");
      card.append(el("strong", word || "∅"), el("span", "[" + lo + ", " + hi + "]"),
        named("b", "estimate", estimate + " ± " + radius));
      return card;
    }));
    $("frontier").replaceChildren(...frontier.map(p => {
      const b = el("button");
      b.setAttribute("aria-pressed", String(p === best));
      const top = frontier[0].radius;
      const percent = top ? Number(p.radius * 1000n / top)/10 : 0;
      b.style.setProperty("--fraction", percent + "%");
      b.append(el("span","Spend " + p.cost),el("b","±" + p.radius),el("span",planLabel(selected(p.mask))));
      b.addEventListener("click", () => {
        $("budget").value = String(p.cost);
        render();
        $("frontier").querySelector('[aria-pressed="true"]').focus();
      });
      return b;
    }));
    $("ledger").replaceChildren(...coeff.map(({key, lo, hi}, i) => {
      const li = el("li");
      li.append(el("b", key || "∅"), el("span", best.mask & (1 << i) ? "Read" : "Unread"));
      li.append(el("p", "Copies by target · " + counts.map(row => row[i]).join(" / ") +
        " · Width per copy " + (hi - lo)));
      return li;
    }));
    $("results").hidden = false;
  }
  function preset(name) {
    const x = examples[name];
    $("targets").value = x.targets;
    $("budget").value = x.budget;
    $("rows").replaceChildren();
    x.rows.forEach(addRow);
    render();
  }
  document.querySelectorAll("[data-case]").forEach(b => b.addEventListener("click", () => preset(b.dataset.case)));
  $("add").addEventListener("click", () => {
    addRow(["","0","1","1","0"]).querySelector("input").focus();
    render();
  });
  $("editor").addEventListener("input", render);
  $("savePlan").addEventListener("click", () => {
    const blob = new Blob([receipt(snapshot())], {type:"application/json"});
    const a = el("a");
    a.download = "TokenLib-QueryLab.json";
    a.href = URL.createObjectURL(blob);
    a.click();
    setTimeout(() => URL.revokeObjectURL(a.href), 10000);
  });
  function drawCut(preset) {
    const d = Number($("depth").value);
    const n = (1n << BigInt(d)) - 1n;
    $("depthText").textContent = d;
    if (preset === "first") $("hiddenCut").value = "0";
    if (preset === "last") $("hiddenCut").value = String(n);
    if (preset === "middle") $("hiddenCut").value = String((n + 1n)/2n);
    $("cutResult").hidden = true;
    $("cutError").textContent = "";
    try {
      const {steps, value} = locate(d, $("hiddenCut").value);
      $("adaptive").textContent = steps.length;
      $("fixed").textContent = n.toLocaleString("en-US");
      $("cutAnswer").textContent = "Recovered " + value.toLocaleString("en-US") + " ones.";
      $("bits").replaceChildren(...steps.map(s=>{
        const digit = el("span",Number(s.bit));
        digit.className = s.bit ? "one" : "zero";
        return digit;
      }));
      $("cutSteps").replaceChildren(...steps.map(s=>el("li",
        "Index " + s.key + " → " + Number(s.bit) + " · Remaining [" + s.lo + ", " + s.hi + "]")));
      $("cutResult").hidden = false;
    } catch(err) { $("cutError").textContent = err.message; }
  }
  $("depth").addEventListener("input", () => drawCut("middle"));
  $("hiddenCut").addEventListener("input", () => drawCut());
  for (const k of ["first","last","middle"]) $(k+"Cut").addEventListener("click",()=>drawCut(k));
  drawCut();
  preset("shared");
})();
