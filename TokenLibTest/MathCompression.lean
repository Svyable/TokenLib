-- SPDX-License-Identifier: 0BSD
import TokenLib.Semantics.MathSpelling

namespace TokenLibTest.Compression
open TokenLib.MathCompression

def square : Key := ⟨['²'], [['^','2'], ['^','{','2','}']]⟩
def letter : Key := ⟨['α'], ["\\alpha".toList]⟩

theorem shared_label_loses_position :
    ¬ ∃ recover : Unit → Unit → Option Char,
        ∀ c (x : Char), recover c () = some x := by
  intro h
  have hm := (factors_iff (fun _ : Char => ()) (fun _ : Unit => id)).mp h '₂' '²' rfl ()
  contradiction

theorem boundary : restore [letter, square] 5 = some "\\alpha^{2}" ∧
    restore [letter, square] 4 = some "α^{2}" ∧
    restore [letter, square] 6 = none ∧ restore [] 0 = some "" := by decide +kernel

theorem two_bits_short :
    ¬ ∃ (code : List Piece → Nat) (dec : Nat → List Piece),
      ∀ ps, keys ps = [letter, square] → code ps < 4 ∧ dec (code ps) = ps := by
  rw [metadata_iff]
  decide +kernel

theorem eighty_two (ps : List Piece) (h : keys ps = List.replicate 82 square) :
    rank ps < 2 ^ 130 ∧ unrank (List.replicate 82 square) (rank ps) = ps := by
  have lt := rank_lt ps
  rw [h] at lt
  refine ⟨Nat.lt_of_lt_of_le lt ?_, h ▸ unrank_rank ps⟩
  decide +kernel

end TokenLibTest.Compression
