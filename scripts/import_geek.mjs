// SPDX-License-Identifier: 0BSD
// Refresh the local reference using Node 22.13+ and a clone of the pinned project.
// node scripts/import_geek.mjs ../geek-to-me [--check]
// Reads only named blobs at the pin, independent of the clone's working tree.
// The published site and routine tests need neither Git nor a second checkout.
import { execFileSync } from 'node:child_process'
import { stripTypeScriptTypes } from 'node:module'
import { readFileSync, writeFileSync } from 'node:fs'
import assert from 'node:assert/strict'

const source = 'https://github.com/Svyable/geek-to-me'
const commit = 'ad00a85e4a35d1ca4ab0ea082b631bfab72e70f5'
const site = 'https://svyable.github.io/geek-to-me/#/'
const [clone, flag] = process.argv.slice(2)
if (!clone || (flag && flag !== '--check')) {
  throw new Error('Usage: node scripts/import_geek.mjs PATH_TO_GEEK_TO_ME [--check]')
}
function blob(path) {
  return execFileSync('git', ['--no-replace-objects', '-C', clone, 'cat-file', 'blob', commit + ':' + path],
    { encoding: 'utf8', maxBuffer: 8 * 1024 * 1024 })
}
// These specific upstream modules contain data literals and local helpers only.
// Do not run the React app, install upstream packages, or load external indexes.
function load(ts) {
  const js = stripTypeScriptTypes(ts)
  return import('data:text/javascript;base64,' + Buffer.from(js).toString('base64'))
}
const { greekLetters } = await load(blob('src/data/greekLetters.ts'))
const { latinLetters } = await load(blob('src/data/latinLetters.ts'))
// The app resolves duplicate slugs by taking the first. Keep repeated glyphs
// with *different* slugs because they have distinct contextual meanings.
const { allMathSymbols } = await load(blob('src/data/mathSymbols.ts'))
const { notation } = await load(blob('src/lib/notationLab.ts'))
const layouts = blob('src/pages/KeyboardPage.tsx').match(/^const LAYOUTS:[\s\S]*?^};/m)
assert(layouts, 'Keyboard layout declaration missing')
const { LAYOUTS } = await load('export ' + layouts[0])
const keyboards = Object.values(LAYOUTS).map(({ name, keys }) => ({
  name, keys: keys.flat().map(key => key.char)
}))

// KaTeX visual suggestions, never a Unicode or meaning-preserving equivalence.
// See https://katex.org/docs/support_table for the epsilon and phi variants.
// Omicron's upstream ASCII lookalike would silently change the alphabet.
const greekForms = {
  ε: ['\\varepsilon', 'ϵ', '\\epsilon'], φ: ['\\varphi', 'ϕ', '\\phi'],
  θ: ['\\theta', 'ϑ', '\\vartheta'], π: ['\\pi', 'ϖ', '\\varpi'],
  ρ: ['\\rho', 'ϱ', '\\varrho'], σ: ['\\sigma', 'ς', '\\varsigma'], ο: ['']
}
const unique = items => [...new Set(items.filter(Boolean))]
const entries = [
  ...greekLetters.map(g => {
    const [latex, ...aliases] = greekForms[g.lowerChar] ?? [g.latexCode]
    return {
      kind: 'Greek', glyph: g.lowerChar, upper: g.upperChar, latex, aliases,
      name: g.nameEn, category: 'Greek alphabet', description: g.description,
      uses: unique([...g.stemUsageTable.map(u => u.field + ' · ' + u.meaning), ...g.typicalUses]),
      warning: g.confusionWarning ?? '',
      examples: unique([...g.formulaExamples, ...g.stemUsageTable.map(u => u.formula),
        ...g.equationBreakdowns.map(e => e.equation)]),
      url: site + 'letter/' + g.slug
    }
  }),
  ...latinLetters.map(l => ({
    // This registry includes four Greek letters. Do not pair ε with Latin E.
    kind: 'Latin', glyph: l.lower, upper: l.lower.toUpperCase(),
    latex: l.codes.lower.latex ?? '', aliases: l.variants ?? [],
    name: l.name, category: l.category, description: l.description,
    uses: l.uses.map(u => u.domain + ' · ' + u.meaning), warning: l.confusionWarning ?? '',
    examples: unique([...l.uses.map(u => u.example), ...l.equations.map(e => e.equation)]),
    url: site + 'latin/' + l.slug
  })),
  ...allMathSymbols.map(s => {
    const code = s.latexCode ?? ''
    // Split alternative command names, but keep paired delimiters together.
    const [latex, ...other] = ['∧', '∨', '→'].includes(s.char) ? code.split(' ') : [code]
    return {
      kind: 'Symbol', glyph: s.char, upper: '', latex,
      aliases: unique([...other, ...(s.altForms ?? [])]),
      name: s.name, category: s.category, description: s.description,
      uses: s.typicalUses, warning: s.confusionWarning ?? '',
      examples: unique(s.equations.map(e => e.equation)), url: site + 'symbol/' + s.slug
    }
  })
]
function compose(nodes) {
  return nodes.map(node => node.latex ?? compose(node.children)).join('')
}
const equations = JSON.parse(blob('src/data/equationAnatomy.json')).equations.map(e => ({
  title: e.title, field: e.field, latex: compose(e.expression), reading: e.reading,
  parts: e.parts.map(({ latex, title, summary }) => ({ latex, title, summary })),
  url: site + 'lab?equation=' + e.id
}))

const credit = `Geek to Me · notation reference
${source}/tree/${commit}
Originally developed as chedawg/greektome
https://github.com/chedawg/greektome/commit/56d8178e23813d9e8bbaeea94fa10c0c911944bb

Adapted for TokenLib from the letter and symbol registries, keyboard, notation
lab and equation anatomy. No MacTutor index, photographs or external texts
are included. The reference is editorial. Some LaTeX forms depend on packages
or font conventions. Lean input suggestions are editor shortcuts.

${blob('LICENSE').trim()}\n`
const data = { source, commit, entries, keyboards, equations, notation }
for (const [name, text] of [['geek-notation.json', JSON.stringify(data) + '\n'], ['geek-LICENSE.txt', credit]]) {
  const path = new URL('../docs/' + name, import.meta.url)
  if (flag === '--check') assert(readFileSync(path, 'utf8') === text, name + ' differs from pinned extract')
  else writeFileSync(path, text)
}
console.log(`${entries.length} entries, ${keyboards.length} keyboards, ${equations.length} equations`)
