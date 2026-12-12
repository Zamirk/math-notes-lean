import Pandigital.RatioBound

/-!
# Counting multiplication witnesses

The words are read from the units digit upwards. It suffices to show coverage
of all digits, the local carry equations, and distinctness of the input words.
-/

namespace Pandigital

/-- Choose one occurrence of each digit. This gives an injection and hence a
permutation of the positions, whose inverse is the required word. -/
private theorem word_of_coverage {b : ℕ} (f : ℕ → ℕ)
    (h : ∀ v, v < b → ∃ i < b, f i = v) :
    ∃ w : Word b, ∀ i : Fin b, (w i).val = f i.val := by
  let p : Fin b → Fin b := fun v => ⟨(h v v.isLt).choose, (h v v.isLt).choose_spec.1⟩
  have hp (v : Fin b) : f (p v).val = v.val := (h v v.isLt).choose_spec.2
  have hi : Function.Injective p := by
    intro v u he
    apply Fin.ext
    rw [← hp v, ← hp u, he]
  let e := Equiv.ofBijective p (Finite.injective_iff_bijective.mp hi)
  refine ⟨e.symm, fun i => ?_⟩
  have he (v : Fin b) : f (e v).val = v.val := hp v
  exact (he (e.symm i)).symm.trans (by rw [e.apply_symm_apply])

/-- After processing the first n digits only the outgoing carry remains. -/
private theorem carry_prefix {b d : ℕ} (x y c : ℕ → ℕ) (h0 : c 0 = 0)
    (step : ∀ i, i < b → d * x i + c i = y i + b * c (i + 1)) (n : ℕ) (hn : n ≤ b) :
    d * (∑ i ∈ Finset.range n, x i * b ^ i) =
      (∑ i ∈ Finset.range n, y i * b ^ i) + c n * b ^ n := by
  induction n with
  | zero => simp [h0]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih (by omega)]
    calc
      _ = (∑ i ∈ Finset.range n, y i * b ^ i) + (d * x n + c n) * b ^ n := by ring
      _ = _ := by rw [step n hn]; ring

/-- Each parameter supplies a distinct pair of words at ratio d. -/
theorem count_carries {b d : ℕ} {α : Type} [Fintype α] (x y c : α → ℕ → ℕ)
    (hx : ∀ a v, v < b → ∃ i < b, x a i = v)
    (hy : ∀ a v, v < b → ∃ i < b, y a i = v)
    (h0 : ∀ a, c a 0 = 0)
    (hb : ∀ a, c a b = 0)
    (step : ∀ a i, i < b → d * x a i + c a i = y a i + b * c a (i + 1))
    (inj : ∀ a a', (∀ i, i < b → x a i = x a' i) → a = a') :
    Fintype.card α ≤ (pairs b d 1).ncard := by
  obtain ⟨X, hX⟩ := Classical.axiomOfChoice (fun a => word_of_coverage _ (hx a))
  obtain ⟨Y, hY⟩ := Classical.axiomOfChoice (fun a => word_of_coverage _ (hy a))
  rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ]
  apply Set.ncard_le_ncard_of_injOn (fun a => (X a, Y a))
  · intro a _
    change 1 * value (Y a) = d * value (X a)
    simp only [one_mul, value, hX, hY]
    rw [Fin.sum_univ_eq_sum_range (fun i => y a i * b ^ i),
        Fin.sum_univ_eq_sum_range (fun i => x a i * b ^ i),
        carry_prefix _ _ _ (h0 a) (step a) b le_rfl, hb, zero_mul, add_zero]
  · intro a _ a' _ he
    have h : X a = X a' := congrArg Prod.fst he
    apply inj
    intro i hi
    exact (hX a ⟨i, hi⟩).symm.trans (by rw [h]; exact hX a' ⟨i, hi⟩)

end Pandigital
