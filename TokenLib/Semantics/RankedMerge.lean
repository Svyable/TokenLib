import Std

/-!
# A verified ranked byte-merge codec

A rule list has highest priority first. Each step uses the first rule that
matches an adjacent pair, merging its leftmost occurrence. The decoder is a
separate, fixed vocabulary. Rule validity is an explicit byte equality.
No regex pre-tokenizer, Unicode normalization, model inference or learned
meaning is assumed. This is an executable reference specification for a single
pre-segmented byte sequence, not a proof about an external tokenizer.
-/

namespace TokenLib.RankedMerge

structure Rule where
  left : Nat
  right : Nat
  merged : Nat
  deriving Repr, DecidableEq

abbrev Vocabulary := Nat → List UInt8

def decode (v : Vocabulary) (xs : List Nat) : List UInt8 :=
  xs.flatMap v

def Valid (v : Vocabulary) (r : Rule) : Prop :=
  v r.merged = v r.left ++ v r.right

/-- Find the leftmost application of a single merge rule. -/
def mergeFirst (r : Rule) : List Nat → Option (List Nat)
  | x :: y :: xs =>
      if x = r.left ∧ y = r.right then some (r.merged :: xs)
      else (mergeFirst r (y :: xs)).map (x :: ·)
  | _ => none

/-- The first applicable rule wins. List order is the explicit rank convention. -/
def step : List Rule → List Nat → Option (List Nat)
  | [], _ => none
  | r :: rs, xs =>
      match mergeFirst r xs with
      | some ys => some ys
      | none => step rs xs

theorem mergeFirst_sound (v : Vocabulary) (r : Rule) (hr : Valid v r) :
    ∀ xs ys, mergeFirst r xs = some ys →
      decode v ys = decode v xs ∧ ys.length + 1 = xs.length := by
  intro xs
  induction xs with
  | nil => simp [mergeFirst]
  | cons x tail ih =>
      cases tail with
      | nil => simp [mergeFirst]
      | cons y rest =>
          intro ys h
          by_cases hxy : x = r.left ∧ y = r.right
          · rcases hxy with ⟨rfl, rfl⟩
            simp [mergeFirst] at h
            subst ys
            change v r.merged = v r.left ++ v r.right at hr
            simp [decode, hr, List.append_assoc]
          · simp only [mergeFirst, ite_eq_right hxy] at h
            cases he : mergeFirst r (y :: rest) with
            | none => simp [he] at h
            | some zs =>
                simp [he] at h
                subst ys
                obtain ⟨hd, hl⟩ := ih zs he
                constructor
                · simp only [decode, List.flatMap_cons] at hd ⊢
                  exact congrArg (v x ++ ·) hd
                · simp only [List.length_cons] at hl ⊢
                  omega

theorem step_sound (v : Vocabulary) (rules : List Rule)
    (h : ∀ r ∈ rules, Valid v r) :
    ∀ xs ys, step rules xs = some ys →
      decode v ys = decode v xs ∧ ys.length + 1 = xs.length := by
  induction rules with
  | nil => simp [step]
  | cons r rs ih =>
      intro xs ys hs
      cases he : mergeFirst r xs with
      | none =>
          have ht : ∀ r ∈ rs, Valid v r := fun x hx ↦ h x (List.mem_cons_of_mem _ hx)
          exact ih ht xs ys (by simpa [step, he] using hs)
      | some zs =>
          have hz : zs = ys := by simpa [step, he] using hs
          subst ys
          exact mergeFirst_sound v r (h r (by simp)) xs zs he

def runFuel (rules : List Rule) : Nat → List Nat → List Nat
  | 0, xs => xs
  | n + 1, xs =>
      match step rules xs with
      | none => xs
      | some ys => runFuel rules n ys

def encode (rules : List Rule) (xs : List Nat) : List Nat :=
  runFuel rules xs.length xs

theorem runFuel_sound (v : Vocabulary) (rules : List Rule)
    (h : ∀ r ∈ rules, Valid v r) :
    ∀ fuel xs, decode v (runFuel rules fuel xs) = decode v xs := by
  intro fuel
  induction fuel with
  | zero => intro xs; rfl
  | succ n ih =>
      intro xs
      cases he : step rules xs with
      | none => simp [runFuel, he]
      | some ys =>
          rw [runFuel, he]
          exact (ih ys).trans (step_sound v rules h xs ys he).1

theorem step_nil (rules : List Rule) : step rules [] = none := by
  induction rules with
  | nil => rfl
  | cons r rs ih => simpa [step, mergeFirst] using ih

/-- With at least the initial token count of fuel, the encoder reaches a fixed point. -/
theorem runFuel_done (v : Vocabulary) (rules : List Rule)
    (h : ∀ r ∈ rules, Valid v r) :
    ∀ fuel xs, xs.length ≤ fuel → step rules (runFuel rules fuel xs) = none := by
  intro fuel
  induction fuel with
  | zero =>
      intro xs hl
      have hx : xs = [] := List.length_eq_zero_iff.mp (by omega)
      subst xs
      exact step_nil rules
  | succ n ih =>
      intro xs hl
      cases he : step rules xs with
      | none => simp [runFuel, he]
      | some ys =>
          have hlen := (step_sound v rules h xs ys he).2
          rw [runFuel, he]
          exact ih ys (by omega)

theorem encode_sound (v : Vocabulary) (rules : List Rule)
    (h : ∀ r ∈ rules, Valid v r) (xs : List Nat) :
    decode v (encode rules xs) = decode v xs :=
  runFuel_sound v rules h xs.length xs

theorem encode_done (v : Vocabulary) (rules : List Rule)
    (h : ∀ r ∈ rules, Valid v r) (xs : List Nat) :
    step rules (encode rules xs) = none :=
  runFuel_done v rules h xs.length xs (Nat.le_refl _)

def byteSeed (bs : List UInt8) : List Nat := bs.map UInt8.toNat

theorem byteSeed_decode (v : Vocabulary) (h : ∀ b : UInt8, v b.toNat = [b]) :
    ∀ bs, decode v (byteSeed bs) = bs := by
  intro bs
  induction bs with
  | nil => rfl
  | cons b bs ih =>
      change v b.toNat ++ decode v (byteSeed bs) = b :: bs
      rw [h, ih]
      rfl

/-- A valid vocabulary and valid rule table give exact recovery of every byte sequence. -/
theorem byte_round_trip (v : Vocabulary) (rules : List Rule)
    (hb : ∀ b : UInt8, v b.toNat = [b])
    (hr : ∀ r ∈ rules, Valid v r) (bs : List UInt8) :
    decode v (encode rules (byteSeed bs)) = bs :=
  (encode_sound v rules hr (byteSeed bs)).trans (byteSeed_decode v hb bs)

/-- Executable validation of each rank's byte-concatenation obligation. -/
def rulesOK (v : Vocabulary) (rules : List Rule) : Bool :=
  rules.all fun r ↦ decide (v r.merged = v r.left ++ v r.right)

theorem rulesOK_iff (v : Vocabulary) (rules : List Rule) :
    rulesOK v rules = true ↔ ∀ r ∈ rules, Valid v r := by
  simp [rulesOK, Valid, List.all_eq_true]

/-- The reference scheme reserves IDs 0..255 for raw bytes. -/
def baseOK (v : Vocabulary) : Bool :=
  (List.range 256).all fun n ↦ decide (v n = [UInt8.ofNat n])

theorem baseOK_sound (v : Vocabulary) (h : baseOK v = true) (b : UInt8) :
    v b.toNat = [b] := by
  have h' := (List.all_eq_true.mp h) b.toNat (List.mem_range.mpr b.toNat_lt)
  simpa using h'

/-- Decline an inconsistent dictionary rather than silently accepting a bad rule. -/
def checkedEncode (v : Vocabulary) (rules : List Rule) (bs : List UInt8) :
    Option (List Nat) :=
  if baseOK v && rulesOK v rules then some (encode rules (byteSeed bs)) else none

theorem checkedEncode_sound (v : Vocabulary) (rules : List Rule) (bs : List UInt8)
    (ys : List Nat) (h : checkedEncode v rules bs = some ys) :
    decode v ys = bs ∧ step rules ys = none := by
  simp [checkedEncode] at h
  rcases h with ⟨⟨hb, hv⟩, hys⟩
  subst ys
  have hr := (rulesOK_iff v rules).mp hv
  exact ⟨byte_round_trip v rules (baseOK_sound v hb) hr bs,
    encode_done v rules hr (byteSeed bs)⟩

end TokenLib.RankedMerge
