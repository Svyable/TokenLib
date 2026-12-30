// SPDX-License-Identifier: 0BSD
// Browser mirror of TokenLib.VocabularyDesign and TokenExtension.encode.
(function (root) {
  'use strict';

  function scalars(text) {
    if (typeof text !== 'string') throw TypeError('Each row must be a string.');
    if (text.length > 128) throw RangeError('Use at most 64 Unicode scalars in total.');
    if (/[\uD800-\uDFFF]/u.test(text)) throw TypeError('Unpaired UTF-16 surrogate in input.');
    return Array.from(text);
  }

  // Like rowPool followed by eraseDups, preserve the first occurrence in
  // row, start, length order. Record matches separately for each row.
  function prepare(chars, pool) {
    const matches = chars.map((c, i) => {
      const ends = new Map();
      let phrase = c;
      for (let j = i + 1; j < chars.length; j++) {
        phrase += chars[j];
        ends.set(phrase, j + 1);
        pool.add(phrase);
        if (pool.size > 96) throw RangeError('Use at most 96 distinct candidate phrases.');
      }
      return ends;
    });
    return {chars, matches};
  }

  // At each start position, prefer the first optimal macro, then a literal.
  // During the search only the length is needed. Recover the winning parse once.
  function encode({chars, matches}, dictionary, parse) {
    const n = chars.length, cost = new Array(n + 1);
    const next = parse && new Array(n);
    cost[n] = 0;
    for (let i = n - 1; i >= 0; i--) {
      let end = i + 1;
      for (let k = dictionary.length - 1; k >= 0; k--) {
        const j = matches[i].get(dictionary[k]);
        if (j !== undefined && cost[j] <= cost[end]) end = j;
      }
      cost[i] = 1 + cost[end];
      if (parse) next[i] = end;
    }
    if (parse) {
      for (let i = 0; i < n; i = next[i]) {
        parse.push({text: chars.slice(i, next[i]).join(''), macro: next[i] > i + 1});
      }
    }
    return cost[0];
  }

  function invent(rows, slots) {
    if (!Array.isArray(rows)) throw TypeError('Expected an array of rows.');
    if (rows.length > 12) throw RangeError('Use at most 12 rows.');
    if (!Number.isInteger(slots) || slots < 0 || slots > 3) throw RangeError('Choose 0 to 3 slots.');
    const inputs = Array.from(rows, scalars);
    const baseline = inputs.reduce((sum, chars) => sum + chars.length, 0);
    if (baseline > 64) throw RangeError('Use at most 64 Unicode scalars in total.');

    const pool = new Set();
    const corpus = inputs.map(chars => prepare(chars, pool));
    const candidates = Array.from(pool), poolSize = candidates.length;
    const limit = Math.min(poolSize, slots);
    let searches = 1, combinations = 1;
    for (let k = 1; k <= limit; k++) {
      combinations = combinations * (poolSize - k + 1) / k;
      searches += combinations;
    }
    if (searches > 4000) throw RangeError('More than 4000 subsets. Reduce the rows or slot count.');

    // By visiting smaller dictionaries first, then increasing candidate
    // indices, strict improvements implement both tie breaks in Lean.
    let count = baseline, dictionary = [], anchored = null, first = null;
    const chosen = [];
    function visit(start, remaining) {
      if (remaining > 0) {
        for (let i = start; i <= poolSize - remaining; i++) {
          chosen.push(candidates[i]);
          visit(i + 1, remaining - 1);
          chosen.pop();
        }
        return;
      }
      const score = corpus.reduce((sum, row) => sum + encode(row, chosen), 0);
      if (score < count) {
        count = score;
        dictionary = chosen.slice();
        if (chosen.length === 1) first = chosen[0];
      }
      if (slots >= 2 && chosen.includes(first) && (anchored === null || score < anchored)) {
        anchored = score;
      }
    }
    // The empty dictionary costs exactly baseline.
    for (let size = 1; size <= limit; size++) visit(0, size);

    const parses = corpus.map(row => {
      const parse = [];
      encode(row, dictionary, parse);
      return parse;
    });
    const packet = {schema: 'TokenLib.Invent.1', rows: rows.slice(), slots, dictionary, count};
    return {packet, parses, baseline, poolSize, searches, anchored, first};
  }

  root.VocabularyLab = {invent};
})(globalThis);
