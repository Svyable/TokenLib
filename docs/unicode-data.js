// SPDX-License-Identifier: 0BSD
// Paired with scripts/build_unicode.py. The generated data carries Unicode's license.
(() => {
  'use strict';
  const version = '18.0.0';
  const empty = Object.freeze([]);
  let data, loading;

  // Sorted, non-overlapping, inclusive ranges. No 1,114,112-entry lookup table.
  function lookup(ranges, cp) {
    let low = 0, high = ranges.length;
    while (low < high) {
      const mid = (low + high) >>> 1;
      const row = ranges[mid];
      if (cp < row[0]) high = mid;
      else if (cp > row[1]) low = mid + 1;
      else return row;
    }
    return null;
  }

  const hex = cp => cp.toString(16).toUpperCase().padStart(4, '0');

  function info(cp) {
    if (!Number.isInteger(cp) || cp < 0 || cp > 0x10FFFF) {
      throw new RangeError('Expected a code point from U+0000 through U+10FFFF');
    }
    if (!data) throw new Error('Await UnicodeData.load() before lookup');
    const category = lookup(data.categories, cp)[2];
    const block = lookup(data.blocks, cp)?.[2] ?? 'No_Block';
    const script = lookup(data.scripts, cp)?.[2] ?? 'Unknown';
    const aliases = data.aliases[cp] ?? empty;
    let status = 'assigned', name;
    switch (category) {
      case 'Cc':
        status = 'control';
        // Cc has no Unicode Name. Show the first formal alias as its label.
        name = aliases[0];
        break;
      case 'Cs': status = 'surrogate'; break;
      case 'Co': status = 'private-use'; break;
      case 'Cn':
        status = (cp >= 0xFDD0 && cp <= 0xFDEF) || (cp & 0xFFFF) >= 0xFFFE
          ? 'noncharacter' : 'unassigned';
        break;
      default: {
        const [start, , names] = lookup(data.names, cp);
        name = typeof names === 'string' ? names.replace('*', hex(cp)) : names[cp - start];
      }
    }
    // These labels distinguish unnamed ranges from official Name properties.
    name ??= status.replace('-', ' ').toUpperCase() + ' U+' + hex(cp);
    return {cp, name, category, block, script, status, aliases};
  }

  function* named() {
    if (!data) throw new Error('Await UnicodeData.load() before enumeration');
    for (const [start, end] of data.names) {
      for (let cp = start; cp <= end; cp++) yield cp;
    }
  }

  // Default extended clusters, UAX #29 rev. 49 (Unicode 18.0).
  // https://www.unicode.org/reports/tr29/tr29-49.html#Grapheme_Cluster_Boundary_Rules
  const control = g => g === 'Control' || g === 'CR' || g === 'LF';

  function joins(a, b, linked, zwjAfterPicture, oddRI) {
    if (a === 'CR' && b === 'LF') return true;                     // GB3
    if (control(a) || control(b)) return false;                     // GB4-5
    if (a === 'L' && (b === 'L' || b === 'V' || b === 'LV' || b === 'LVT')) return true;
    if ((a === 'LV' || a === 'V') && (b === 'V' || b === 'T')) return true;
    if ((a === 'LVT' || a === 'T') && b === 'T') return true;      // GB6-8
    if (b === 'Extend' || b === 'ZWJ' || b === 'SpacingMark') return true;
    if (a === 'Prepend' || linked || zwjAfterPicture) return true; // GB9-11
    return oddRI && b === 'Regional_Indicator';                    // GB12-13, GB999
  }

  function segment(text) {
    if (typeof text !== 'string') throw new TypeError('Expected a string');
    if (!data) throw new Error('Await UnicodeData.load() before segmentation');
    const clusters = [];
    let start = 0, offset = 0, prev = null;
    let linker = false, picture = false, pictureZWJ = false, oddRI = false;
    for (const ch of text) {
      const cp = ch.codePointAt(0);
      if (cp >= 0xD800 && cp <= 0xDFFF) {
        throw new RangeError('Unpaired surrogate at UTF-16 offset ' + offset);
      }
      const g = lookup(data.graphemes, cp)?.[2] ?? 'Other';
      const incb = lookup(data.conjuncts, cp)?.[2] ?? 'None';
      const pict = lookup(data.pictographs, cp) !== null;
      if (offset && !joins(prev, g, linker && incb === 'Consonant', pictureZWJ && pict, oddRI)) {
        clusters.push(text.slice(start, offset));
        start = offset;
      }
      // Track suffixes instead of rescanning arbitrarily long mark or flag runs.
      // Unicode 18 GB9c requires a linker, with optional InCB extenders.
      linker = incb === 'Linker' || (linker && incb === 'Extend');
      pictureZWJ = picture && g === 'ZWJ';
      picture = pict || (picture && g === 'Extend');
      oddRI = g === 'Regional_Indicator' && !oddRI;
      prev = g;
      offset += ch.length;
    }
    if (offset) clusters.push(text.slice(start));
    return clusters;
  }

  async function read(url) {
    const response = await fetch(url);
    if (!response.ok) throw new Error('Unicode data request failed (' + response.status + ')');
    const raw = await response.json();
    if (raw.schema !== 1 || raw.version !== version) {
      throw new Error('Expected the Unicode ' + version + ' lookup bundle');
    }
    const blocks = raw.blocks.map(([start, end, name]) => ({start, end, name}));
    const emoji = raw.emoji.map(([text, name, group]) => ({text, name, group}));
    for (const list of Object.values(raw.aliases)) Object.freeze(list);
    // Keep the range tables, and expose the indexed lists only in public form.
    const {categories, scripts, names, aliases} = raw;
    const {graphemes, conjuncts, pictographs} = raw;
    data = {categories, scripts, names, aliases, blocks: raw.blocks, graphemes, conjuncts, pictographs};
    Object.assign(api, {blocks, emoji, stats: raw.stats, license: raw.license});
    return api;
  }

  function load(url = './data/unicode.json') {
    if (!loading) {
      loading = read(url).catch(error => {
        loading = undefined;
        throw error;
      });
    }
    return loading;
  }

  const api = {version, load, info, named, segment, blocks: [], emoji: [], stats: null};
  globalThis.UnicodeData = api;
})();
