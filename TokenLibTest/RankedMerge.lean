import TokenLib.Semantics.RankedMerge

namespace TokenLibTest.RankedMerge

open TokenLib.RankedMerge

private def textVocab : Vocabulary
  | 256 => [97, 98]
  | 257 => [98, 99]
  | 258 => [98, 99, 100]
  | n => if n < 256 then [UInt8.ofNat n] else []

private def fastRules : List Rule :=
  [⟨97, 98, 256⟩, ⟨98, 99, 257⟩, ⟨257, 100, 258⟩]

private def alternateRules : List Rule :=
  [⟨98, 99, 257⟩, ⟨257, 100, 258⟩, ⟨97, 98, 256⟩]

/-- Rank order changes segmentation even though both dictionaries decode identically. -/
theorem overlapping_rank_choice :
    encode fastRules [97, 98, 99, 100] = [256, 99, 100] ∧
    encode alternateRules [97, 98, 99, 100] = [97, 258] := by decide

set_option maxRecDepth 4096 in
theorem invalid_rule_rejected :
    checkedEncode textVocab [⟨97, 98, 257⟩] [97, 98] = none := by decide

set_option maxRecDepth 4096 in
theorem checked_valid_example :
    checkedEncode textVocab fastRules [97, 98, 99, 100] = some [256, 99, 100] := by decide

/-!
Actual isolated source data measured using npm tiktoken 1.0.22. These restricted
tables replay only the observed subscript-one fragment. No claim about the full
external tokenizer, pre-tokenization or all other merges.
-/
private def commonByte : Vocabulary
  | 158 => [226]
  | 224 => [130]
  | 223 => [129]
  | _ => []

private def clV : Vocabulary
  | 16275 => [226, 130]
  | 32086 => [226, 130, 129]
  | n => commonByte n

private def oV : Vocabulary
  | 38207 => [226, 130]
  | n => commonByte n

private def clRules : List Rule :=
  [⟨158, 224, 16275⟩, ⟨16275, 223, 32086⟩]

private def oRules : List Rule :=
  [⟨158, 224, 38207⟩]

theorem subscript_fixture_rules_valid : rulesOK clV clRules = true ∧
    rulesOK oV oRules = true := by decide

/-- Same Unicode scalar, different isolated model token streams. -/
theorem subscript_one_fixture :
    encode clRules [158, 224, 223] = [32086] ∧
    encode oRules [158, 224, 223] = [38207, 223] ∧
    decode clV [32086] = [226, 130, 129] ∧
    decode oV [38207, 223] = [226, 130, 129] := by decide

end TokenLibTest.RankedMerge
