// SPDX-License-Identifier: 0BSD
// Browser counterpart of TokenLib.AsciiSpelling and TokenLib.GlyphWire.
// Input is scalar text. No normalization, segmentation or model vocabulary.
(function (root) {
  'use strict';

  const printable = n => n >= 0x20 && n <= 0x7e;
  const surrogate = n => n >= 0xd800 && n <= 0xdfff;
  const slash = '\\';

  function fail(offset, message) {
    throw new Error('At position ' + (offset + 1) + ' — ' + message);
  }

  // A part cannot finish with a high surrogate and borrow a low one from
  // the next part. Validate each string before assembling the wire.
  function* scalars(text) {
    if (typeof text !== 'string') throw new TypeError('Expected text.');
    let offset = 0;
    for (const c of text) {
      if (surrogate(c.codePointAt(0))) fail(offset, 'Isolated UTF-16 surrogate.');
      yield c;
      offset += c.length;
    }
  }

  // TokenLib.ScalarAtlas.slotChar and charSlot, in code point order.
  function slotChar(id) {
    if (!Number.isInteger(id) || id < 0 || id >= 137468)
      throw new RangeError('Use an integer private slot from 0 to 137467.');
    return String.fromCodePoint(id < 6400 ? 0xe000 + id :
      id < 71934 ? 0xf0000 + id - 6400 : 0x100000 + id - 71934);
  }

  function slotOf(c) {
    if (typeof c !== 'string' || c.length === 0)
      throw new TypeError('Expected one Unicode scalar.');
    const n = c.codePointAt(0);
    if (surrogate(n) || c.length !== (n > 0xffff ? 2 : 1))
      throw new TypeError('Expected one Unicode scalar.');
    if (n >= 0xe000 && n <= 0xf8ff) return n - 0xe000;
    if (n >= 0xf0000 && n <= 0xffffd) return 6400 + n - 0xf0000;
    if (n >= 0x100000 && n <= 0x10fffd) return 71934 + n - 0x100000;
    return null;
  }

  // TokenLib.AsciiSpelling.encode and decode. Printable ASCII is literal
  // except for the doubled escape. Other scalars use minimal uppercase hex.
  function spell(text) {
    let out = '';
    for (const c of scalars(text)) {
      const n = c.codePointAt(0);
      if (c === slash) out += slash + slash;
      else if (printable(n)) out += c;
      else out += '\\u{' + n.toString(16).toUpperCase() + '}';
    }
    return out;
  }

  // Keep ASCII offsets so even inner wire errors point into the pasted text.
  function* parse(ascii) {
    if (typeof ascii !== 'string') throw new TypeError('Expected printable ASCII.');
    for (let i = 0; i < ascii.length;) {
      if (!printable(ascii.charCodeAt(i))) fail(i, 'Expected printable ASCII.');
      if (ascii[i] !== slash) {
        yield [ascii[i], i];
        i++;
      } else if (ascii[i + 1] === slash) {
        yield [slash, i];
        i += 2;
      } else {
        const match = /^\\u\{(0|[1-9A-F][0-9A-F]{0,5})\}/.exec(ascii.slice(i, i + 10));
        if (!match) fail(i, 'Use a doubled backslash or an escape such as \\u{3C0}.');
        const n = Number.parseInt(match[1], 16);
        if (surrogate(n) || n > 0x10ffff) fail(i, 'Expected a Unicode scalar.');
        if (printable(n)) fail(i, 'Write printable ASCII directly and double backslashes.');
        yield [String.fromCodePoint(n), i];
        i += match[0].length;
      }
    }
  }

  function read(ascii) {
    let text = '';
    for (const [c] of parse(ascii)) text += c;
    return text;
  }

  // TokenLib.Portable.pack = AsciiSpelling.encode after GlyphWire.encode.
  // Bare private glyphs denote slots. Escape literal private glyphs and
  // literal backslashes before using the outer printable-ASCII codec.
  function pack(parts) {
    if (!Array.isArray(parts)) throw new TypeError('Expected an array of text and slot IDs.');
    let wire = '';
    for (const part of parts) {
      if (typeof part === 'string') {
        for (const c of scalars(part)) {
          if (c === slash || slotOf(c) !== null) wire += slash;
          wire += c;
        }
      } else {
        wire += slotChar(part);
      }
    }
    return spell(wire);
  }

  // TokenLib.Portable.unpack. Adjacent literals form one nonempty string.
  function unpack(ascii) {
    const parts = [];
    let text = '';
    let escape = -1;
    for (const [c, i] of parse(ascii)) {
      const slot = slotOf(c);
      if (escape !== -1) {
        if (c !== slash && slot === null)
          fail(escape, 'Only a private glyph or backslash can follow a wire escape.');
        text += c;
        escape = -1;
      } else if (c === slash) {
        escape = i;
      } else if (slot !== null) {
        if (text) parts.push(text);
        parts.push(slot);
        text = '';
      } else {
        text += c;
      }
    }
    if (escape !== -1) fail(escape, 'Incomplete wire escape.');
    if (text) parts.push(text);
    return parts;
  }

  // Keep the format and atom tags shared by the UI and the Lean cross-checks.
  function certificate(mode, parts) {
    if (mode !== 'text' && mode !== 'tagged') throw new TypeError('Unknown format mode.');
    if (mode === 'text' && (parts.length !== 1 || typeof parts[0] !== 'string'))
      throw new TypeError('Text mode expects a single string.');
    const ascii = mode === 'text' ? spell(parts[0]) : pack(parts);
    const atoms = parts.flatMap(p => typeof p === 'string' ?
      Array.from(p, c => [0, c.codePointAt(0)]) : [[1, p]]);
    if (atoms.length > 4096) throw new RangeError('Use at most 4,096 atoms per certificate.');
    return {format:'TokenLib.Portable.1', mode, atoms, ascii};
  }

  root.Portable = {spell, read, pack, unpack, slotChar, slotOf, certificate};
})(globalThis);
