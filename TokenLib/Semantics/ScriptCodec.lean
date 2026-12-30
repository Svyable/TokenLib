-- SPDX-License-Identifier: 0BSD
import Std
import Lean.Elab.Command

/-!
# Lossless subscripts and superscripts over a declared alphabet

This is an opt-in spelling convention for compact single-scalar scripts.
The pairs below use single-scalar Unicode compatibility decompositions
(`<sub>` and `<super>` from UnicodeData.txt, Unicode 18.0, license in
`scripts/unicode-sources.json`). For a, o and ɜ the later code point is the
chosen spelling (ᵃ, ᵒ, ᶟ), excluding ª, º and ᵌ. The five multi-letter marks
fall outside this alphabet. A modifier letter can also have a phonetic
meaning. Nothing here infers intent or normalizes arbitrary text.

The baseline for ⁻ and ₋ is U+2212 MINUS SIGN. A converter accepting U+002D too
would need provenance to undo that choice. Glyphs count Unicode scalars here,
independently of the font, grapheme boundaries, UTF-16 width or model token IDs.
-/

namespace TokenLib.ScriptCodec

inductive Level where
  | sub
  | sup
  deriving Repr, DecidableEq

abbrev Tagged := Level × Char

/-- Emit literal scalars to avoid replaying the UTF-8 decoder for every lookup. -/
local macro "scalars!" s:str : term => do
  let chars : Array Lean.Term := s.getString.toList.toArray.map fun c => Lean.quote c
  `([$[$chars],*])

def subBase := scalars! "0123456789+−=()aehijklmnoprstuvxəβγρφχwyzɣабвгдежзиклопсуфхцчшъыґіѕџ"
def subGlyph := scalars! "₀₁₂₃₄₅₆₇₈₉₊₋₌₍₎ₐₑₕᵢⱼₖₗₘₙₒₚᵣₛₜᵤᵥₓₔᵦᵧᵨᵩᵪ₝₞₟𝿐𞁑𞁒𞁓𞁔𞁕𞁖𞁗𞁘𞁙𞁚𞁛𞁜𞁝𞁞𞁟𞁠𞁡𞁢𞁣𞁤𞁥𞁦𞁧𞁨𞁩𞁪"
def supBase := scalars! "0123456789+−=()abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRTUVWəβγδθφχɦɹɻʁɣʕէիյნÆƎȢɐɑᴂɛɜŋɔᴖᴗᴝɯᴥнɒɕðɟɡɥɨɩɪᵻʝɭᶅʟɱɰɲɳɴɵɸʂʃƫʉʊᴜʋʌʐʑʒⵡ一二三四上中下甲乙丙丁天地人ъьꝯSĦœꜧꬷɫꭒʍːˑæʙɓʣꭦʥʤɖɗᶑɘɞʩɤɢɠʛħʜɧʄʪʫɬ𝼄ꞎɮ𝼅ʎ𝼆øɶɷɺ𝼈ɽɾʀʨʦꭧʧʈⱱʏʡʢʘǀǁǂ𝼊𝼞ʇʖʗʞ𝼋𝽗𝽘𝽙ᴘƀđǥłƚ𝽐𝼾ɉᵿ𝼿ƞɼȸȹ𝼫𝼙ʆᶘ𝼬𝼜ʓᶚᴅᴀᴇɿʅʮʯȡȴȵȶψωᶁꞕᶇᶊᶎƈƙƥʠƭ𝼉абвгдежзиклмопрстуфхцчшыэюꚉәіјөүӏҫꙑұ"
def supGlyph := scalars! "⁰¹²³⁴⁵⁶⁷⁸⁹⁺⁻⁼⁽⁾ᵃᵇᶜᵈᵉᶠᵍʰⁱʲᵏˡᵐⁿᵒᵖ𐞥ʳˢᵗᵘᵛʷˣʸᶻᴬᴮꟲᴰᴱꟳᴳᴴᴵᴶᴷᴸᴹᴺᴼᴾꟴᴿᵀᵁⱽᵂᵊᵝᵞᵟᶿᵠᵡʱʴʵʶˠˤ՘֋֌ჼᴭᴲᴽᵄᵅᵆᵋᶟᵑᵓᵔᵕᵙᵚᵜᵸᶛᶝᶞᶡᶢᶣᶤᶥᶦᶧᶨᶩᶪᶫᶬᶭᶮᶯᶰᶱᶲᶳᶴᶵᶶᶷᶸᶹᶺᶼᶽᶾⵯ㆒㆓㆔㆕㆖㆗㆘㆙㆚㆛㆜㆝㆞㆟ꚜꚝꝰ꟱ꟸꟹꭜꭝꭞꭟꭩ𐞁𐞂𐞃𐞄𐞅𐞇𐞈𐞉𐞊𐞋𐞌𐞍𐞎𐞏𐞐𐞑𐞒𐞓𐞔𐞕𐞖𐞗𐞘𐞙𐞚𐞛𐞜𐞝𐞞𐞟𐞠𐞡𐞢𐞣𐞤𐞦𐞧𐞨𐞩𐞪𐞫𐞬𐞭𐞮𐞯𐞰𐞲𐞳𐞴𐞵𐞶𐞷𐞸𐞹𐞺𐞻𐞼𐞽𐞾𐞿𝿍𝿎𝿏𝿑𝿒𝿓𝿔𝿕𝿖𝿗𝿘𝿙𝿚𝿛𝿜𝿝𝿞𝿟𝿠𝿡𝿢𝿣𝿤𝿥𝿦𝿧𝿨𝿩𝿪𝿫𝿬𝿭𝿮𝿯𝿰𝿱𝿲𝿳𝿴𝿵𝿶𝿷𝿸𝿹𝿺𝿻𝿼𝿽𝿾𝿿𞀰𞀱𞀲𞀳𞀴𞀵𞀶𞀷𞀸𞀹𞀺𞀻𞀼𞀽𞀾𞀿𞁀𞁁𞁂𞁃𞁄𞁅𞁆𞁇𞁈𞁉𞁊𞁋𞁌𞁍𞁎𞁏𞁐𞁫𞁬𞁭"

def table : List (Tagged × Char) :=
  ((subBase.map (Prod.mk Level.sub)).zip subGlyph) ++
  ((supBase.map (Prod.mk Level.sup)).zip supGlyph)

def pack (a : Tagged) : Option Char := table.lookup a

def unpack (c : Char) : Option Tagged := (table.map Prod.swap).lookup c

/-- Check the two zips never truncate input. -/
theorem dimensions :
    subBase.length = 68 ∧ subGlyph.length = 68 ∧
    supBase.length = 300 ∧ supGlyph.length = 300 ∧ table.length = 368 := by
  decide +kernel

/- Kernel-friendly certificate: each scalar index sets a fresh bit. The
   soundness proof applies to any list, with no trust in the index choice. -/
private def fresh (mask : Nat) : List Nat → Bool
  | [] => true
  | x :: xs => !mask.testBit x && fresh (mask ||| (1 <<< x)) xs

private theorem fresh_sound (xs : List Nat) (mask : Nat) (h : fresh mask xs = true) :
    xs.Nodup ∧ ∀ x ∈ xs, mask.testBit x = false := by
  induction xs generalizing mask with
  | nil => simp
  | cons x xs ih =>
    simp only [fresh, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨ht, hs⟩ := ih _ h.2
    refine ⟨List.nodup_cons.mpr ⟨?_, ht⟩, ?_⟩
    · intro hm
      have := hs x hm
      simp [Nat.testBit_or, Nat.one_shiftLeft] at this
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hm
      · exact h.1
      · have := hs y hm
        simp only [Nat.testBit_or, Bool.or_eq_false_iff] at this
        exact this.1

private theorem nodupBy {α : Type} (f : α → Nat) (xs : List α)
    (h : fresh 0 (xs.map f) = true) : xs.Nodup :=
  (List.pairwise_map.mp (List.nodup_iff_pairwise_ne.mp (fresh_sound _ _ h).1)).imp
    (fun hneq heq => hneq (congrArg f heq))

/-- No duplicate tagged bases or emitted glyphs across the entire alphabet. -/
theorem table_unique :
    (table.map Prod.fst).Nodup ∧ (table.map Prod.snd).Nodup := by
  constructor
  · apply nodupBy (fun a => 2 * a.2.toNat + if a.1 = .sub then 0 else 1)
    decide +kernel
  · apply nodupBy Char.toNat
    decide +kernel

private theorem lookup_iff {α β : Type} [BEq α] [LawfulBEq α]
    (xs : List (α × β)) (h : (xs.map Prod.fst).Nodup) (a : α) (b : β) :
    xs.lookup a = some b ↔ (a, b) ∈ xs := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    obtain ⟨k, v⟩ := p
    simp only [List.map_cons, List.nodup_cons] at h
    by_cases he : a = k
    · subst a
      have hnot : (k, b) ∉ xs := fun hmem => h.1 (List.mem_map_of_mem hmem)
      simp [hnot, eq_comm]
    · have hne : (a == k) = false := by simp [he]
      simp [List.lookup_cons, hne, he, ih h.2]

theorem pack_iff (a : Tagged) (c : Char) : pack a = some c ↔ (a, c) ∈ table :=
  lookup_iff table table_unique.1 a c

theorem unpack_iff (c : Char) (a : Tagged) : unpack c = some a ↔ (a, c) ∈ table := by
  have hn : ((table.map Prod.swap).map Prod.fst).Nodup := by
    simpa [Function.comp_def] using table_unique.2
  rw [unpack, lookup_iff _ hn, List.mem_map]
  constructor
  · rintro ⟨⟨b, d⟩, hm, he⟩
    cases he
    exact hm
  · intro hm
    exact ⟨(a, c), hm, rfl⟩

theorem pack_iff_unpack (a : Tagged) (c : Char) : pack a = some c ↔ unpack c = some a :=
  (pack_iff a c).trans (unpack_iff c a).symm

/-- The tag may change at every scalar. One unsupported pair rejects the run. -/
def encode (xs : List Tagged) : Option (List Char) := xs.mapM pack

def decode (cs : List Char) : Option (List Tagged) := cs.mapM unpack

private theorem mapM_cons_some {α β : Type} (f : α → Option β)
    (a : α) (xs : List α) (b : β) (ys : List β) :
    (a :: xs).mapM f = some (b :: ys) ↔ f a = some b ∧ xs.mapM f = some ys := by
  rw [List.mapM_cons]
  cases f a <;> cases xs.mapM f <;> simp

private theorem mapM_nil_out {α β : Type} (f : α → Option β) (xs : List α) :
    xs.mapM f = some [] ↔ xs = [] := by
  cases xs with
  | nil => simp
  | cons a xs =>
    rw [List.mapM_cons]
    cases f a <;> cases xs.mapM f <;> simp

/-- Exact two-way specification, including mixed positions and empty runs. -/
theorem encode_iff_decode (xs : List Tagged) (cs : List Char) :
    encode xs = some cs ↔ decode cs = some xs := by
  unfold encode decode
  induction xs generalizing cs with
  | nil => simp [mapM_nil_out, eq_comm]
  | cons a xs ih =>
    cases cs with
    | nil => rw [mapM_nil_out]; simp
    | cons c cs => rw [mapM_cons_some, mapM_cons_some, pack_iff_unpack, ih]

theorem encode_injective {xs ys : List Tagged} {cs : List Char}
    (hx : encode xs = some cs) (hy : encode ys = some cs) : xs = ys :=
  Option.some.inj (((encode_iff_decode _ _).mp hx).symm.trans ((encode_iff_decode _ _).mp hy))

private theorem mapM_defined {α β : Type} (f : α → Option β) (xs : List α) :
    (xs.mapM f).isSome = true ↔ ∀ a ∈ xs, (f a).isSome = true := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    rw [List.mapM_cons, List.forall_mem_cons, ← ih]
    cases f a <;> cases xs.mapM f <;> simp

theorem encode_defined (xs : List Tagged) :
    (encode xs).isSome = true ↔ ∀ a ∈ xs, ∃ c, (a, c) ∈ table := by
  rw [encode, mapM_defined]
  simp only [Option.isSome_iff_exists, pack_iff]

theorem decode_defined (cs : List Char) :
    (decode cs).isSome = true ↔ ∀ c ∈ cs, ∃ a, (a, c) ∈ table := by
  rw [decode, mapM_defined]
  simp only [Option.isSome_iff_exists, unpack_iff]

theorem encode_length {xs : List Tagged} {cs : List Char}
    (h : encode xs = some cs) : cs.length = xs.length := by
  unfold encode at h
  induction xs generalizing cs with
  | nil => simp at h; simp [← h]
  | cons a xs ih =>
    cases cs with
    | nil => rw [mapM_nil_out] at h; contradiction
    | cons c cs => simp [ih ((mapM_cons_some _ _ _ _ _).mp h).2]

/-- Apply one position to a baseline string. -/
def raise? (l : Level) (s : String) : Option String :=
  (encode (s.toList.map (Prod.mk l))).map String.ofList

/-- Accept exactly the requested position throughout the input. -/
def lower? (l : Level) (s : String) : Option String := do
  let xs ← decode s.toList
  if xs.all (fun a => a.1 == l) then some (String.ofList (xs.map Prod.snd)) else none

private theorem retag (l : Level) (xs : List Tagged)
    (h : xs.all (fun a => a.1 == l) = true) :
    (xs.map Prod.snd).map (Prod.mk l) = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨k, c⟩ := a
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    rw [List.map_cons, List.map_cons, ih h.2, h.1]

theorem raise_iff_lower (l : Level) (s t : String) :
    raise? l s = some t ↔ lower? l t = some s := by
  unfold raise? lower?
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨cs, he, rfl⟩
    rw [String.toList_ofList, (encode_iff_decode _ _).mp he]
    simp [Function.comp_def]
  · intro h
    cases hd : decode t.toList with
    | none => simp [hd] at h
    | some xs =>
      simp only [hd, bind, Option.bind] at h
      split at h
      · rename_i hall
        cases h
        rw [String.toList_ofList, retag l xs hall]
        exact ⟨t.toList, (encode_iff_decode _ _).mpr hd, String.ofList_toList⟩
      · contradiction

/-- Erasing the level destroys information even on well-formed mixed runs.
Every binary choice of positions on the same repeated digit has the same
baseline. Distinct choices must give distinct successful spellings. -/
theorem digit_positions (ls : List Level) :
    let xs := ls.map (fun l => (l, '2'))
    (xs.map Prod.snd = List.replicate ls.length '2') ∧
      (encode xs = some (ls.map (fun l => if l = .sub then '₂' else '²'))) := by
  have hs : pack (.sub, '2') = some '₂' ∧ pack (.sup, '2') = some '²' := by decide +kernel
  induction ls with
  | nil => exact ⟨rfl, rfl⟩
  | cons l ls ih =>
    constructor
    · rw [List.map_cons, List.map_cons, ih.1, List.length_cons, List.replicate_succ]
    · rw [List.map_cons, List.map_cons, encode, mapM_cons_some]
      exact ⟨by cases l <;> simp [hs.1, hs.2], ih.2⟩

theorem no_level_recovery :
    ¬ ∃ f : List Char → List Char,
      ∀ xs cs, encode xs = some cs → f (xs.map Prod.snd) = cs := by
  rintro ⟨f, hf⟩
  have h₁ : f ['2'] = ['₂'] := hf _ _ (digit_positions [.sub]).2
  have h₂ : f ['2'] = ['²'] := hf _ _ (digit_positions [.sup]).2
  exact (by decide : ['₂'] ≠ ['²']) (h₁.symm.trans h₂)

/-! ## Exact cost of reversible level erasure

The receiver gets the baseline string for free, and an arbitrary metadata
value drawn from a fixed finite list. We count available values, independent
of serialization. The lower bound uses only runs of the digit 2. -/

def Recovers {α : Type} (n : Nat) (states : List α) (code : List Tagged → α)
    (restore : List Char → α → Option (List Char)) : Prop :=
  ∀ xs cs, xs.length = n → encode xs = some cs →
    code xs ∈ states ∧ restore (xs.map Prod.snd) (code xs) = some cs

/-- A counting witness. The actual encoder only projects the level vector. -/
def patterns : Nat → List (List Level)
  | 0 => [[]]
  | n + 1 => (patterns n).map (.sub :: ·) ++ (patterns n).map (.sup :: ·)

theorem patterns_length (n : Nat) : (patterns n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [patterns, ih, Nat.pow_succ, Nat.mul_two]

theorem mem_patterns (n : Nat) (ls : List Level) : ls ∈ patterns n ↔ ls.length = n := by
  induction n generalizing ls with
  | zero => simp [patterns]
  | succ n ih =>
    cases ls with
    | nil => simp [patterns]
    | cons l ls => cases l <;> simp [patterns, ih]

theorem patterns_nodup (n : Nat) : (patterns n).Nodup := by
  induction n with
  | zero => simp [patterns]
  | succ n ih =>
    have hc (l : Level) : ((patterns n).map (l :: ·)).Nodup :=
      List.pairwise_map.mpr (ih.imp fun h he => h (List.cons.inj he).2)
    refine List.nodup_append.mpr ⟨hc .sub, hc .sup, ?_⟩
    intro a ha b hb
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
    simp

theorem metadata_lower {α : Type} {n : Nat} {states : List α} {code : List Tagged → α}
    {restore : List Char → α → Option (List Char)}
    (h : Recovers n states code restore) : 2 ^ n ≤ states.length := by
  let tag (ls : List Level) := ls.map (fun l => (l, '2'))
  let glyphs (ls : List Level) := ls.map (fun l => if l = .sub then '₂' else '²')
  have hc (ls : List Level) (hl : ls ∈ patterns n) :
      code (tag ls) ∈ states ∧
      restore (List.replicate n '2') (code (tag ls)) = some (glyphs ls) := by
    have hlen := (mem_patterns n ls).mp hl
    have ht := h (tag ls) (glyphs ls) (by simp [tag, hlen]) (digit_positions ls).2
    have hb : (tag ls).map Prod.snd = List.replicate n '2' := hlen ▸ (digit_positions ls).1
    rw [hb] at ht
    exact ht
  have hd : ((patterns n).map (code ∘ tag)).Nodup := by
    apply List.pairwise_map.mpr
    apply (patterns_nodup n).imp_of_mem
    intro a b ha hb hne he
    have hu := (hc a ha).2
    rw [show code (tag a) = code (tag b) from he, (hc b hb).2] at hu
    have heq : tag a = tag b := encode_injective (digit_positions a).2
      (show encode (tag b) = some (glyphs a) from ((digit_positions b).2.trans hu))
    exact hne (by simpa [tag, Function.comp_def] using congrArg (List.map Prod.fst) heq)
  have hs : (patterns n).map (code ∘ tag) ⊆ states := by
    intro i hi
    obtain ⟨ls, hl, rfl⟩ := List.mem_map.mp hi
    exact (hc ls hl).1
  simpa [patterns_length] using hd.length_le_of_subset hs

/-- One bit per scalar suffices on all encodable inputs of the given length. -/
theorem metadata_attained (n : Nat) :
    (patterns n).length = 2 ^ n ∧
    Recovers n (patterns n) (List.map Prod.fst) (fun cs ls => encode (ls.zip cs)) := by
  refine ⟨patterns_length n, ?_⟩
  intro xs cs hl he
  have hz := List.zip_of_prod (xs := xs) rfl rfl
  exact ⟨(mem_patterns n _).mpr (by simp [hl]), (congrArg encode hz.symm).trans he⟩

/-- A fixed metadata budget works exactly at or above the binary threshold. -/
theorem metadata_budget_iff (n budget : Nat) :
    (∃ (α : Type) (states : List α), ∃ code restore,
      states.length ≤ budget ∧ Recovers n states code restore) ↔ 2 ^ n ≤ budget := by
  constructor
  · rintro ⟨_, _, _, _, hlen, hr⟩
    exact Nat.le_trans (metadata_lower hr) hlen
  · intro h
    exact ⟨List Level, patterns n, _, _, by rwa [patterns_length], (metadata_attained n).2⟩

end TokenLib.ScriptCodec
