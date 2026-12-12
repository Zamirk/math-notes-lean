import Pandigital.RatioBound

/-!
We choose three independent orderings of the labels within a fixed carry pattern.
Each ordering is a permutation of the numbers from zero to k − 1.
-/

namespace Pandigital

abbrev Triple (k : ℕ) := Word k × Word k × Word k

def atN {k : ℕ} (σ : Word k) (i : ℕ) : ℕ :=
  if h : i < k then (σ ⟨i,h⟩).val else 0

theorem atN_lt {k : ℕ} (σ : Word k) {i : ℕ} (h : i < k) : atN σ i < k := by
  rw [atN, dif_pos h]
  exact Fin.isLt _

theorem atN_onto {k : ℕ} (σ : Word k) {v : ℕ} (h : v < k) : ∃ i < k, atN σ i = v := by
  obtain ⟨i, hi⟩ := σ.surjective ⟨v,h⟩
  exact ⟨i.val, i.isLt, by rw [atN, dif_pos i.isLt]; exact congrArg Fin.val hi⟩

theorem atN_ext {k : ℕ} {σ τ : Word k} (h : ∀ i, i < k → atN σ i = atN τ i) :
    σ = τ := by
  ext i
  simpa only [atN, dif_pos i.isLt] using h i.val i.isLt

theorem triple_large {m : ℕ} (hm : 4 ≤ m) :
    3*m+2 < Fintype.card (Triple (m-1)) := by
  simp only [Triple, Word, Fintype.card_prod, Fintype.card_perm, Fintype.card_fin]
  have h : m ≤ Nat.factorial (m-1) := by
    have := Nat.lt_factorial_self (n := m-1) (by omega)
    omega
  have h' := Nat.mul_le_mul h (Nat.mul_le_mul (show 4 ≤ Nat.factorial (m-1) by omega)
    (show 4 ≤ Nat.factorial (m-1) by omega))
  omega

end Pandigital
