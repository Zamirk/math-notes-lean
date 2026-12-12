import Pandigital.Carry
import Pandigital.Families

/-!
# Multiplication by three in bases divisible by three

The incoming carries repeat 0, 1, 2 from the units position. Each carry
class has its own independent permutation of the remainders modulo m.
-/

namespace Pandigital

variable {m : ℕ}

private def input (a : Triple m) (i : ℕ) : ℕ :=
  if i % 3 = 0 then m + atN a.1 (i / 3)
  else if i % 3 = 1 then 2*m + atN a.2.1 (i / 3)
  else atN a.2.2 (i / 3)

private def output (a : Triple m) (i : ℕ) : ℕ :=
  if i % 3 = 0 then 3 * atN a.1 (i / 3)
  else if i % 3 = 1 then 3 * atN a.2.1 (i / 3) + 1
  else 3 * atN a.2.2 (i / 3) + 2

private theorem input_onto (a : Triple m) (v : ℕ) (hv : v < 3*m) :
    ∃ i < 3*m, input a i = v := by
  by_cases h : v < m
  · obtain ⟨i, hi, he⟩ := atN_onto a.2.2 h
    refine ⟨3*i + 2, by omega, ?_⟩
    simp [input, show (3*i + 2) % 3 = 2 by omega, show (3*i + 2) / 3 = i by omega, he]
  by_cases h' : v < 2*m
  · obtain ⟨i, hi, he⟩ := atN_onto a.1 (show v - m < m by omega)
    refine ⟨3*i, by omega, ?_⟩
    simp [input, he, Nat.add_sub_of_le (show m ≤ v by omega)]
  · obtain ⟨i, hi, he⟩ := atN_onto a.2.1 (show v - 2*m < m by omega)
    refine ⟨3*i + 1, by omega, ?_⟩
    simp [input, show (3*i + 1) % 3 = 1 by omega, show (3*i + 1) / 3 = i by omega, he,
      Nat.add_sub_of_le (show 2*m ≤ v by omega)]

private theorem output_onto (a : Triple m) (v : ℕ) (hv : v < 3*m) :
    ∃ i < 3*m, output a i = v := by
  have h : v / 3 < m := by omega
  by_cases h0 : v % 3 = 0
  · obtain ⟨i, hi, he⟩ := atN_onto a.1 h
    refine ⟨3*i, by omega, ?_⟩
    simp [output, he]
    omega
  by_cases h1 : v % 3 = 1
  · obtain ⟨i, hi, he⟩ := atN_onto a.2.1 h
    refine ⟨3*i + 1, by omega, ?_⟩
    simp [output, show (3*i + 1) % 3 = 1 by omega, show (3*i + 1) / 3 = i by omega, he]
    omega
  · obtain ⟨i, hi, he⟩ := atN_onto a.2.2 h
    refine ⟨3*i + 2, by omega, ?_⟩
    simp [output, show (3*i + 2) % 3 = 2 by omega, show (3*i + 2) / 3 = i by omega, he]
    omega

private theorem input_injective (a a' : Triple m)
    (h : ∀ i, i < 3*m → input a i = input a' i) : a = a' := by
  refine Prod.ext (atN_ext ?_) (Prod.ext (atN_ext ?_) (atN_ext ?_))
  · intro i hi
    simpa [input] using h (3*i) (by omega)
  · intro i hi
    simpa [input, show (3*i + 1) % 3 = 1 by omega, show (3*i + 1) / 3 = i by omega]
      using h (3*i + 1) (by omega)
  · intro i hi
    simpa [input, show (3*i + 2) % 3 = 2 by omega, show (3*i + 2) / 3 = i by omega]
      using h (3*i + 2) (by omega)

theorem zero_case (hm : 4 ≤ m) : 3*m < (pairs (3*m) 3 1).ncard := by
  have ht := triple_large (show 4 ≤ m + 1 by omega)
  rw [Nat.add_sub_cancel] at ht
  apply lt_of_lt_of_le (show 3*m < Fintype.card (Triple m) by omega)
  apply count_carries input output (fun _ i => i % 3) input_onto output_onto
    (by intro; rfl) (by intro; omega) _ input_injective
  intro a i _
  unfold input output
  split_ifs
  · rw [show (i + 1) % 3 = 1 by omega]
    omega
  · rw [show (i + 1) % 3 = 2 by omega]
    omega
  · rw [show (i + 1) % 3 = 0 by omega]
    omega

end Pandigital
