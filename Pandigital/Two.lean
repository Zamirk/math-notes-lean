import Pandigital.Carry
import Pandigital.Families

/-!
# Multiplication by three in base 3m + 2

Read from the units digit. The first five positions have outputs 3, 1, 0, 4, 2.
They return the carry to zero. The remaining triples have incoming carries 0, 2, 1.
Each class can be permuted independently.
-/

namespace Pandigital
namespace Two

variable {m : ℕ}

private def x (m : ℕ) (a : Triple (m - 1)) : ℕ → ℕ
  | 0 => 1
  | 1 => m + 1
  | 2 => 2 * m + 1
  | 3 => 2 * m + 2
  | 4 => 0
  | j + 5 =>
    if j % 3 = 0 then 2 * m + 3 + atN a.1 (j / 3)
    else if j % 3 = 1 then m + 2 + atN a.2.1 (j / 3)
    else 2 + atN a.2.2 (j / 3)

private def y (m : ℕ) (a : Triple (m - 1)) : ℕ → ℕ
  | 0 => 3
  | 1 => 1
  | 2 => 0
  | 3 => 4
  | 4 => 2
  | j + 5 =>
    if j % 3 = 0 then 5 + 3 * atN a.1 (j / 3)
    else if j % 3 = 1 then 6 + 3 * atN a.2.1 (j / 3)
    else 7 + 3 * atN a.2.2 (j / 3)

private def c (m : ℕ) (_ : Triple (m - 1)) : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => 1
  | 3 => 2
  | 4 => 2
  | j + 5 => if j % 3 = 0 then 0 else if j % 3 = 1 then 2 else 1

private theorem covers_input (hm : 4 ≤ m) (a : Triple (m-1)) (v : ℕ) (hv : v < 3*m+2) :
    ∃ i < 3*m+2, x m a i = v := by
  by_cases h : v = 0
  · exact ⟨4, by omega, h.symm⟩
  by_cases h : v = 1
  · exact ⟨0, by omega, h.symm⟩
  by_cases h : v ≤ m
  · obtain ⟨i, hi, e⟩ := atN_onto a.2.2 (v := v-2) (by omega)
    refine ⟨3*i + 2 + 5, by omega, ?_⟩
    rw [x, if_neg (by omega), if_neg (by omega), show (3*i+2)/3=i by omega, e]
    omega
  by_cases h : v = m+1
  · exact ⟨1, by omega, h.symm⟩
  by_cases h : v ≤ 2*m
  · obtain ⟨i, hi, e⟩ := atN_onto a.2.1 (v := v-(m+2)) (by omega)
    refine ⟨3*i + 1 + 5, by omega, ?_⟩
    rw [x, if_neg (by omega), if_pos (by omega), show (3*i+1)/3=i by omega, e]
    omega
  by_cases h : v = 2*m+1
  · exact ⟨2, by omega, h.symm⟩
  by_cases h : v = 2*m+2
  · exact ⟨3, by omega, h.symm⟩
  obtain ⟨i, hi, e⟩ := atN_onto a.1 (v := v-(2*m+3)) (by omega)
  refine ⟨3*i + 5, by omega, ?_⟩
  rw [x, if_pos (by omega), show 3*i/3=i by omega, e]
  omega

private theorem covers_output (hm : 4 ≤ m) (a : Triple (m-1)) (v : ℕ) (hv : v < 3*m+2) :
    ∃ i < 3*m+2, y m a i = v := by
  by_cases h : v < 5
  · match v with
    | 0 => exact ⟨2, by omega, rfl⟩
    | 1 => exact ⟨1, by omega, rfl⟩
    | 2 => exact ⟨4, by omega, rfl⟩
    | 3 => exact ⟨0, by omega, rfl⟩
    | 4 => exact ⟨3, by omega, rfl⟩
    | _ + 5 => omega
  by_cases h0 : (v-5)%3 = 0
  · obtain ⟨i, hi, e⟩ := atN_onto a.1 (v := (v-5)/3) (by omega)
    refine ⟨3*i + 5, by omega, ?_⟩
    rw [y, if_pos (by omega), show 3*i/3=i by omega, e]
    omega
  by_cases h1 : (v-5)%3 = 1
  · obtain ⟨i, hi, e⟩ := atN_onto a.2.1 (v := (v-5)/3) (by omega)
    refine ⟨3*i + 1 + 5, by omega, ?_⟩
    rw [y, if_neg (by omega), if_pos (by omega), show (3*i+1)/3=i by omega, e]
    omega
  obtain ⟨i, hi, e⟩ := atN_onto a.2.2 (v := (v-5)/3) (by omega)
  refine ⟨3*i + 2 + 5, by omega, ?_⟩
  rw [y, if_neg (by omega), if_neg (by omega), show (3*i+2)/3=i by omega, e]
  omega

private theorem step (a : Triple (m-1)) (i : ℕ) :
    3 * x m a i + c m a i = y m a i + (3*m+2) * c m a (i + 1) := by
  match i with
  | 0 | 1 | 2 | 3 | 4 => simp [x, y, c] <;> omega
  | j + 5 =>
    rw [show j + 5 + 1 = j + 1 + 5 by omega, x, y, c, c]
    split_ifs <;> omega

private theorem recover (a a' : Triple (m-1))
    (h : ∀ i, i < 3*m+2 → x m a i = x m a' i) : a = a' := by
  refine Prod.ext (atN_ext ?_) (Prod.ext (atN_ext ?_) (atN_ext ?_))
  · intro i hi
    have e := h (3*i + 5) (by omega)
    simp only [x, if_pos (show 3*i%3 = 0 by omega), show 3*i/3=i by omega] at e
    omega
  · intro i hi
    have e := h (3*i + 1 + 5) (by omega)
    simp only [x, if_neg (show (3*i+1)%3 ≠ 0 by omega),
      if_pos (show (3*i+1)%3 = 1 by omega), show (3*i+1)/3=i by omega] at e
    omega
  · intro i hi
    have e := h (3*i + 2 + 5) (by omega)
    simp only [x, if_neg (show (3*i+2)%3 ≠ 0 by omega),
      if_neg (show (3*i+2)%3 ≠ 1 by omega), show (3*i+2)/3=i by omega] at e
    omega

end Two

open Two

theorem two_case {m : ℕ} (hm : 4 ≤ m) : 3*m+2 < (pairs (3*m+2) 3 1).ncard := by
  refine lt_of_lt_of_le (triple_large hm)
    (count_carries (x m) (y m) (c m) (covers_input hm) (covers_output hm)
      (fun _ => rfl) ?_ (fun a i _ => step a i) recover)
  intro a
  rw [show 3*m+2 = 3*(m-1)+5 by omega, c, if_pos (by omega)]

end Pandigital
