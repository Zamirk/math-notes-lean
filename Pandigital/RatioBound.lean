import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Ring

/-!
# Upper bound for the proposed ratio in MathOverflow 176028, question 2

The divisibility argument is inspired by Air-crypto's review of A212958
at https://github.com/lefttosolve2/open-math-agents/issues/158308.
-/

namespace Pandigital

/-- A word uses each digit exactly once, with the units position indexed by zero. -/
abbrev Word (b : ℕ) := Equiv.Perm (Fin b)

variable {b : ℕ}

def value (w : Word b) : ℕ := ∑ i : Fin b, (w i).val * b ^ i.val

/-- Ordered pairs with the given numerator and denominator, in cross-multiplied form. -/
def pairs (b n d : ℕ) : Set (Word b × Word b) := {w | d * value w.2 = n * value w.1}

def num (b : ℕ) : ℕ := (b - 2) * b ^ b + 1

def den (b : ℕ) : ℕ := b ^ b - b ^ 2 + b - 1

private theorem expand (a : ℕ) {n : ℕ} (f : Fin n → ℕ) :
    Nat.ofDigits a (List.ofFn f) = ∑ i : Fin n, f i * a ^ i.val := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, Nat.ofDigits_cons, ih, Fin.sum_univ_succ, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

private theorem valid (w : Word b) :
    ∀ x ∈ List.ofFn (fun i => (w i).val), x < b := by
  intro x hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  exact (w i).isLt

/-- The fixed length of words makes the value injective even with leading zeros. -/
theorem value_injective (hb : 1 < b) : Function.Injective (@value b) := by
  intro u v huv
  have he := Nat.ofDigits_inj_of_len_eq hb (by simp) (valid u) (valid v)
    (by simpa only [expand, value] using huv)
  exact Equiv.ext fun i => Fin.ext (congrFun (List.ofFn_injective he) i)

theorem value_lt (hb : 1 < b) (w : Word b) : value w < b ^ b := by
  simpa only [expand, value, List.length_ofFn] using Nat.ofDigits_lt_base_pow_length hb (valid w)

theorem value_pos (hb : 1 < b) (w : Word b) : 0 < value w := by
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  obtain ⟨i, hi⟩ := w.surjective ⟨1, hb⟩
  refine ⟨i, Finset.mem_univ _, ?_⟩
  rw [hi]
  exact Nat.mul_pos Nat.one_pos (Nat.pow_pos (by omega))

private theorem value_mod (hb : 1 < b) (w : Word b) :
    value w ≡ ∑ i : Fin b, i.val [MOD b - 1] := by
  have h : b ≡ 1 [MOD b - 1] := ((Nat.modEq_iff_dvd' hb.le).mpr dvd_rfl).symm
  have hw := Nat.ofDigits_modEq' _ _ _ h (List.ofFn (fun i => (w i).val))
  simp only [expand, one_pow, mul_one] at hw
  rw [Equiv.sum_comp w Fin.val] at hw
  exact hw

/-- Reflection of the digits avoids any parity split in the digit sum. -/
theorem dvd_value_add (hb : 1 < b) (u v : Word b) :
    b - 1 ∣ value u + value v := by
  have hs : (∑ i : Fin b, i.val) + (∑ i : Fin b, i.val) = b * (b - 1) := by
    conv_lhs => rhs; rw [← Equiv.sum_comp Fin.revPerm Fin.val]
    rw [← Finset.sum_add_distrib]
    have h (i : Fin b) : i.val + (Fin.revPerm i).val = b - 1 := by
      change i.val + i.rev.val = b - 1
      rw [Fin.val_rev]
      omega
    simp only [h]
    simp
  have hv := (value_mod hb u).add (value_mod hb v)
  rw [hs] at hv
  exact Nat.modEq_zero_iff_dvd.mp (hv.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)))

theorem num_pos (b : ℕ) : 0 < num b := Nat.succ_pos _

theorem den_pos (hb : 3 ≤ b) : 0 < den b := by
  unfold den
  omega

private theorem identity (hb : 3 ≤ b) :
    num b = (b - 2) * den b + (b - 1) ^ 3 := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ≤ b by omega)
  have he : (2+c) ^ (2+c) = den (2+c) + (c^2 + 3*c + 3) := by
    have hp : (2+c)^2 ≤ (2+c)^(2+c) := Nat.pow_le_pow_right (by omega) (by omega)
    have hs : (2+c)^2 = c^2 + 4*c + 4 := by ring
    unfold den
    omega
  unfold num
  rw [show 2+c-2 = c by omega, show 2+c-1 = c+1 by omega, he]
  ring

/-- Cross-multiplied form of the requirement that the proposed ratio lies in (1, b). -/
theorem ratio_range (hb : 3 ≤ b) : den b < num b ∧ num b < b * den b := by
  constructor
  · rw [identity hb]
    have h : den b ≤ (b - 2) * den b := Nat.le_mul_of_pos_left _ (by omega)
    exact h.trans_lt (Nat.lt_add_of_pos_right (Nat.pow_pos (by omega)))
  · have hp : b^3 ≤ b^b := Nat.pow_le_pow_right (by omega) hb
    have hs : b^2 ≤ b^b := Nat.pow_le_pow_right (by omega) (by omega)
    have hl : b ≤ b^2 := by
      rw [pow_two]
      exact Nat.le_mul_of_pos_left _ (by omega)
    have hd : b * den b + b^3 + b = b * b^b + b^2 := by
      have h : den b + b^2 + 1 = b^b + b := by
        unfold den
        omega
      calc
        _ = b * (den b + b^2 + 1) := by ring
        _ = _ := by rw [h]; ring
    have hn : (b - 2) * b^b + 2 * b^b = b * b^b := by
      rw [← add_mul, Nat.sub_add_cancel (by omega)]
    unfold num
    omega

/-- The parameter of a pair at the proposed ratio. -/
def index (w : Word b × Word b) : ℕ := (value w.2 - (b - 2) * value w.1) / (b - 1)

theorem index_spec (hb : 3 ≤ b) (w : Word b × Word b) :
    (b - 1) * index w = value w.2 - (b - 2) * value w.1 := by
  apply Nat.mul_div_cancel'
  have he : (b - 1) * value w.1 = (b - 2) * value w.1 + value w.1 := by
    rw [show b - 1 = b - 2 + 1 by omega, add_mul, one_mul]
  have h := Nat.dvd_sub (dvd_value_add (by omega) w.2 w.1)
    (dvd_mul_right (b - 1) (value w.1))
  rwa [he, Nat.add_sub_add_right] at h

/-- Both coordinates are determined by the single index, after multiplying by
a factor that is positive for the bases in question. -/
theorem index_coordinates (hb : 3 ≤ b) {w : Word b × Word b}
    (hw : w ∈ pairs b (num b) (den b)) :
    (b - 1)^2 * value w.1 = den b * index w ∧
    (b - 1)^2 * value w.2 = num b * index w := by
  change den b * value w.2 = num b * value w.1 at hw
  have hx : (b - 1)^2 * value w.1 = den b * index w := by
    apply Nat.mul_left_cancel (show 0 < b - 1 by omega)
    rw [mul_left_comm _ (den b), index_spec hb, Nat.mul_sub_left_distrib, hw,
      ← mul_assoc (den b), mul_comm (den b), ← Nat.sub_mul, identity hb, Nat.add_sub_cancel_left]
    ring
  refine ⟨hx, Nat.mul_left_cancel (den_pos hb) ?_⟩
  rw [mul_left_comm (den b), hw, mul_left_comm _ (num b), hx, mul_left_comm]

private theorem base_inequality (hb : 3 ≤ b) :
    (b - 1)^2 * b^b ≤ num b * (b + 1) := by
  have he : (b - 1)^2 ≤ (b - 2) * (b + 1) := by
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hb
    have h : (3+c-2) * (3+c+1) = (3+c-1)^2 + c := by
      rw [show 3+c-2=c+1 by omega, show 3+c-1=c+2 by omega]
      ring
    rw [h]
    exact Nat.le_add_right _ _
  calc
    _ ≤ ((b - 2) * (b + 1)) * b^b := Nat.mul_le_mul_right _ he
    _ = ((b - 2) * b^b) * (b + 1) := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.le_succ _)

theorem index_range (hb : 3 ≤ b) {w : Word b × Word b}
    (hw : w ∈ pairs b (num b) (den b)) : 0 < index w ∧ index w ≤ b := by
  have hy := (index_coordinates hb hw).2
  have hp : 0 < (b - 1)^2 := Nat.pow_pos (by omega)
  constructor
  · apply (Nat.mul_pos_iff_of_pos_left (num_pos b)).mp
    rw [← hy]
    exact Nat.mul_pos hp (value_pos (by omega) _)
  · apply Nat.le_of_lt_succ
    apply Nat.lt_of_mul_lt_mul_left (a := num b)
    rw [← hy]
    exact (Nat.mul_lt_mul_of_pos_left (value_lt (by omega) _) hp).trans_le (base_inequality hb)

theorem index_injOn (hb : 3 ≤ b) : Set.InjOn index (pairs b (num b) (den b)) := by
  intro u hu v hv he
  obtain ⟨ux, uy⟩ := index_coordinates hb hu
  obtain ⟨vx, vy⟩ := index_coordinates hb hv
  rw [he] at ux uy
  have hp : 0 < (b - 1)^2 := Nat.pow_pos (by omega)
  have hi := value_injective (show 1 < b by omega)
  exact Prod.ext (hi (Nat.mul_left_cancel hp (ux.trans vx.symm)))
    (hi (Nat.mul_left_cancel hp (uy.trans vy.symm)))

theorem ratio_bound (hb : 3 ≤ b) : (pairs b (num b) (den b)).ncard ≤ b := by
  calc
    _ ≤ (↑(Finset.Ioc 0 b) : Set ℕ).ncard :=
      Set.ncard_le_ncard_of_injOn index
        (fun _ hw => Finset.mem_Ioc.mpr (index_range hb hw)) (index_injOn hb)
    _ = b := by rw [Set.ncard_coe_finset, Nat.card_Ioc, Nat.sub_zero]

end Pandigital
