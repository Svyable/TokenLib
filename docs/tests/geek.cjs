// SPDX-License-Identifier: 0BSD
const test = require('node:test')
const assert = require('node:assert/strict')
const fs = require('node:fs')
const { source, commit, entries, keyboards, equations, notation } = require('../geek-notation.json')
const site = 'https://svyable.github.io/geek-to-me/#/'

function nonempty(value) {
  assert.equal(typeof value, 'string')
  assert.ok(value.trim().length > 0 && value.isWellFormed())
}

test('reference links and coverage match the pinned public registries', () => {
  assert.equal(source, 'https://github.com/Svyable/geek-to-me')
  assert.equal(commit, 'ad00a85e4a35d1ca4ab0ea082b631bfab72e70f5')
  const license = fs.readFileSync(require.resolve('../geek-LICENSE.txt'), 'utf8')
  for (const text of [commit, 'chedawg/greektome', 'MIT License', 'Copyright (c) 2026 Sven Benson']) {
    assert.ok(license.includes(text))
  }
  const registries = {Greek: ['letter', 24], Latin: ['latin', 30], Symbol: ['symbol', 352]}
  assert.equal(new Set(entries.map(e => e.url)).size, 406)
  for (const [kind, [route, count]] of Object.entries(registries)) {
    const rows = entries.filter(e => e.kind === kind)
    assert.equal(rows.length, count)
    for (const e of rows) {
      assert.ok(e.url.startsWith(site + route + '/'))
      assert.match(e.url.slice(site.length + route.length + 1), /^[a-z\d_-]+$/)
      for (const x of [e.name, e.glyph, e.description, e.category]) nonempty(x)
      for (const x of [e.upper, e.warning, e.latex]) assert.equal(typeof x, 'string')
      for (const list of [e.uses, e.examples, e.aliases]) {
        assert.ok(Array.isArray(list))
        list.forEach(nonempty)
      }
    }
  }
  assert.equal(entries.filter(e => e.kind === 'Latin' && /^[a-z]$/.test(e.glyph)).length, 26)
  assert.equal(entries.flatMap(e => e.examples).length, 686)
  assert.equal(entries.flatMap(e => e.uses).length, 1217)
})

test('preserve alternative meanings, case, combining sequences and presentation variants', () => {
  assert.deepEqual(entries.filter(e => e.glyph === 'π').map(e => e.kind), ['Greek', 'Latin', 'Symbol'])
  assert.ok(entries.filter(e => e.glyph === '⊥').length > 1)
  assert.ok(entries.some(e => e.glyph === 'z\u0304' && e.latex === '\\bar{z}'))
  for (const e of entries.filter(e => e.glyph === 'ε')) {
    assert.equal(e.upper, 'Ε') // U+0395, distinct from LATIN CAPITAL LETTER E
    assert.equal(e.latex, '\\varepsilon')
  }
  assert.equal(entries.find(e => e.glyph === 'ο').latex, '')
  assert.equal(entries.find(e => e.glyph === 'φ').latex, '\\varphi')
})

test('preserve keyboard order, hints and nested LaTeX anatomy', () => {
  assert.equal(keyboards.length, 7)
  const keys = keyboards.flatMap(k => k.keys)
  assert.equal(keys.length, 196)
  assert.equal(new Set(keys).size, 188)
  assert.deepEqual(keys.slice(0, 3), ['α', 'β', 'γ'])
  keys.forEach(nonempty)
  assert.equal(notation.length, 10)
  assert.equal(notation.find(n => n.glyph === 'ℕ').lean, '\\nat')
  assert.equal(new Set(equations.map(e => e.url)).size, 29)
  assert.equal(equations.flatMap(e => e.parts).length, 134)
  for (const eq of equations) {
    assert.ok(eq.url.startsWith(site + 'lab?equation='))
    for (const x of [eq.latex, eq.title, eq.field, eq.reading]) nonempty(x)
    assert.ok(eq.parts.length > 0)
    for (const p of eq.parts) [p.title, p.summary, p.latex].forEach(nonempty)
  }
  assert.equal(equations.find(e => e.url.endsWith('=growth-theorem')).latex,
    '\\boxed{\\mathfrak u_{514}\\mathrel{=}\\mathfrak d}')
})
