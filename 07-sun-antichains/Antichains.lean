import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

-- SPDX-License-Identifier: Apache-2.0
-- Credit: @Zamirk, assisted by OpenAI Codex (GPT-6).
-- Based on @rleshner's proof, https://github.com/lefttosolve2/open-math-agents/pull/40957

/-!
# A logarithmic bound for Sun's divisibility antichains

Retain @rleshner's idea of adding odd terms to a scaled representation.
One power of two u and six choices of coefficients suffice for all n ≥ 224.
Each recursive target m is at least five, so no repairs are needed.
The odd terms are all 1 modulo 16 and have ratio less than 16.
The sharper bound for n ≥ 3 is at most 3 log₁₀ n terms, with equality at ten.
-/

namespace SunAntichain

/-- An allowed summand in Zhi-Wei Sun's question. -/
def Allowed (x : ℕ) : Prop := ∃ a b : ℕ, x = 2^a + 4^b

/-- Distinct summands cannot divide one another. -/
abbrev Incomparable (s : Finset ℕ) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ∣ y → x = y

/-- A representation with the two conditions asked for in OEIS A226806. -/
def Valid (n : ℕ) (s : Finset ℕ) : Prop :=
  (∀ x ∈ s, Allowed x) ∧ (∑ x ∈ s, x) = n ∧ Incomparable s

private abbrev Good (n : ℕ) (s : Finset ℕ) : Prop :=
  (∑ x ∈ s, x) = n ∧ Incomparable s ∧
  2^s.card ≤ n ∧ (3 ≤ n → 10^s.card ≤ n^3)

private def Represented (n : ℕ) : Prop :=
  ∃ s : Finset ℕ, (∀ x ∈ s, Allowed x) ∧ Good n s

/-- Unique scale up to the endpoints. -/
private lemma scale (n : ℕ) (hn : 224 ≤ n) :
    ∃ k : ℕ, 4 ≤ k ∧ 14 * 2^k ≤ n ∧ n < 28 * 2^k := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 448
    · exact ⟨4, by decide, hn, h⟩
    obtain ⟨k, hk, hl, hu⟩ := ih (n/2) (by omega) (by omega)
    exact ⟨k+1, by omega, by rw [pow_succ]; omega, by rw [pow_succ]; omega⟩

/-- Write n as 4m and between zero and three terms 2^j u + 1, all greater than m. -/
private lemma choose {n u : ℕ} (hu : 16 ≤ u) (h4 : 4 ∣ u)
    (lo : 14*u ≤ n) (hi : n < 28*u) :
    ∃ (m a : ℕ) (c : Finset ℕ), 5 ≤ m ∧ a*m ≤ n ∧
      2^c.card ≤ a ∧ 10^c.card ≤ a^3 ∧
      (∀ j ∈ c, j ≤ 4 ∧ m ≤ 2^j*u) ∧ (∑ j ∈ c, (2^j*u+1)) + 4*m = n := by
  obtain ⟨t, ht⟩ := h4
  rcases (by omega : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3) with e|e|e|e
  · refine ⟨n/4, 1, ∅, ?_⟩
    simp; omega
  · refine ⟨(n-8*u)/4, 3, {3}, ?_⟩
    norm_num; omega
  · refine ⟨(n-12*u)/4, 5, {2,3}, ?_⟩
    norm_num [Finset.sum_insert, Finset.card_insert_of_notMem]; omega
  · by_cases h : n < 15*u+4
    · refine ⟨(n-11*u)/4, 10, {0,1,3}, ?_⟩
      norm_num [Finset.sum_insert, Finset.card_insert_of_notMem]; omega
    by_cases h' : n < 22*u+4
    · refine ⟨(n-14*u)/4, 10, {1,2,3}, ?_⟩
      norm_num [Finset.sum_insert, Finset.card_insert_of_notMem]; omega
    by_cases h'' : n < 23*u+4
    · refine ⟨(n-19*u)/4, 10, {0,1,4}, ?_⟩
      norm_num [Finset.sum_insert, Finset.card_insert_of_notMem]; omega
    · refine ⟨(n-22*u)/4, 10, {1,2,4}, ?_⟩
      norm_num [Finset.sum_insert, Finset.card_insert_of_notMem]; omega

private lemma incomparable {x y : ℕ} (hx : x%16=1) (hy : y%16=1)
    (lt : y < 16*x) (div : x ∣ y) : x = y := by
  obtain ⟨q, rfl⟩ := div
  have hq : q < 16 := by
    by_contra! h
    have := Nat.mul_le_mul_left x h
    omega
  rw [Nat.mul_mod, hx, one_mul, Nat.mod_mod, Nat.mod_eq_of_lt hq] at hy
  rw [hy, mul_one]

/-- Multiplication by four preserves the summand shape. The new odd terms exceed
every unscaled summand, so none can divide a scaled summand. -/
private lemma grow (n : ℕ) (hn : 224 ≤ n)
    (ih : ∀ m < n, 5 ≤ m → Represented m) : Represented n := by
  obtain ⟨k, hk, lo, hi⟩ := scale n hn
  let u := 2^k
  have hu : 16 ≤ u := Nat.pow_le_pow_right (n:=2) (i:=4) (by decide) hk
  have hd : 16 ∣ u := Nat.pow_dvd_pow 2 hk
  obtain ⟨m, a, c, hm, size, binary, decimal, small, total⟩ := choose hu (dvd_trans (by decide : 4 ∣ 16) hd) lo hi
  obtain ⟨s, hs, sum, anti, bound⟩ := ih m (by omega) hm
  let f (i : ℕ) := 2^i * u + 1
  let g (j : ℕ) := 4*j
  have fi : Function.Injective f := by
    intro i j h
    exact Nat.pow_right_injective (by decide : 2 ≤ 2)
      (Nat.mul_right_cancel (by omega : 0 < u) (Nat.add_right_cancel h))
  have gi : Function.Injective g := fun _ _ h => Nat.mul_left_cancel (by decide : 0 < 4) h
  have info {x} (hx : x ∈ c.image f) :
      x%16=1 ∧ m < x ∧ u < x ∧ x ≤ 16*u+1 := by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨le, lt⟩ := small i hi
    have := dvd_mul_of_dvd_right hd (2^i)
    have low := Nat.mul_le_mul_right u (Nat.one_le_pow i 2 (by decide))
    have high := Nat.mul_le_mul_right u (Nat.pow_le_pow_right (n:=2) (by decide) le)
    dsimp [f]
    omega
  have apart (x) (hx : x ∈ c.image f) (y) (hy : y ∈ s.image g) : ¬ x ∣ y ∧ ¬ y ∣ x := by
    obtain ⟨mod, lim, _⟩ := info hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    have odd : Odd x := Nat.odd_iff.mpr (by omega)
    have cop : x.Coprime 4 := (Nat.coprime_two_right.mpr odd).pow_right 2
    have hjm : j ≤ m := sum ▸ Finset.single_le_sum (f:=id) (fun _ _ => Nat.zero_le _) hj
    have hp : 0 < j := by obtain ⟨a,b,rfl⟩ := hs j hj; positivity
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have := Nat.le_of_dvd hp (cop.dvd_of_dvd_mul_left h)
      omega
    · have := dvd_trans (dvd_mul_right 4 j) h
      omega
  have dis := Finset.disjoint_left.mpr fun x hx hy => (apart x hx x hy).1 (dvd_refl x)
  refine ⟨c.image f ∪ s.image g, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h
      exact ⟨i+k, 0, by simp [f,u,pow_add]⟩
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
      obtain ⟨a,b,rfl⟩ := hs j hj
      exact ⟨a+2,b+1,by dsimp [g]; rw [pow_add,pow_succ]; ring⟩
  · rw [Finset.sum_union dis, Finset.sum_image fi.injOn, Finset.sum_image gi.injOn]
    dsimp [g]
    rw [← Finset.mul_sum, sum]
    exact total
  · intro x hx y hy d
    rcases Finset.mem_union.mp hx with ax|bx <;> rcases Finset.mem_union.mp hy with ay|by'
    · obtain ⟨px, _, lx, _⟩ := info ax
      obtain ⟨py, _, _, uy⟩ := info ay
      exact incomparable px py (by omega) d
    · exact ((apart x ax y by').1 d).elim
    · exact ((apart y ay x bx).2 d).elim
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp bx
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp by'
      exact congrArg g (anti i hi j hj (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 4) d))
  · rw [Finset.card_union_of_disjoint dis, Finset.card_image_of_injective _ fi,
      Finset.card_image_of_injective _ gi, pow_add]
    refine ⟨(Nat.mul_le_mul binary bound.1).trans size, fun _ => ?_⟩
    rw [pow_add]
    calc
      _ ≤ a^3 * m^3 := Nat.mul_le_mul decimal (bound.2 (by omega))
      _ = (a*m)^3 := (mul_pow a m 3).symm
      _ ≤ n^3 := Nat.pow_le_pow_left size 3

/- The first 224 rows of @rleshner's certificate. Encode an exponent pair
(a,b) as 4a+b, since every b in these rows is at most three. -/
private def codes : Array (List ℕ) := #[
  [], [], [0], [4], [], [8], [5], [0,8],
  [9], [12], [0,4,8], [0,12], [13], [8,9], [8,12], [5,12],
  [0,8,12], [16], [6], [0,16], [17], [12,13], [8,16], [4,17],
  [14], [9,16], [5,17], [0,4,8,16], [9,17], [8,14], [13,6], [4,9,17],
  [18], [20], [8,13,16], [0,20], [21], [8,18], [8,20], [5,20],
  [0,8,20], [8,21], [12,20], [8,5,18], [9,21], [13,20], [8,9,20], [8,12,20],
  [22], [16,18], [16,20], [6,20], [17,18], [8,22], [8,16,18], [4,17,18],
  [17,21], [12,22], [8,16,21], [5,17,20], [14,21], [8,14,18], [8,12,22], [13,6,20],
  [9,17,21], [24], [7], [0,24], [25], [20,21], [0,4,24], [4,25],
  [15], [8,25], [5,25], [12,7], [9,25], [8,15], [13,7], [4,9,25],
  [26], [20,22], [16,24], [4,26], [6,7], [17,24], [5,26], [12,13,7],
  [17,25], [12,26], [14,7], [4,17,25], [13,26], [9,17,24], [8,16,15], [8,14,7],
  [23], [16,26], [6,26], [12,14,7], [18,25], [8,23], [21,7], [4,18,25],
  [14,26], [12,23], [8,20,25], [8,21,7], [6,14,7], [8,18,15], [8,12,23], [8,5,18,25],
  [18,26], [16,23], [6,23], [4,18,26], [17,23], [17,18,24], [8,16,23], [8,6,23],
  [22,15], [8,22,25], [12,16,23], [12,22,7], [13,18,26], [8,22,15], [14,21,7], [8,12,16,23],
  [27], [28], [16,20,26], [0,28], [29], [8,27], [8,28], [5,28],
  [0,8,28], [8,29], [12,28], [8,5,27], [9,29], [12,29], [8,9,28], [8,12,28],
  [30], [16,27], [16,28], [6,28], [17,27], [8,30], [6,29], [4,17,27],
  [17,29], [14,28], [8,16,29], [8,6,29], [14,29], [8,14,27], [8,14,28], [13,6,28],
  [9,17,29], [16,30], [20,28], [16,6,27], [17,30], [21,28], [8,16,30], [8,20,28],
  [21,29], [8,18,29], [8,21,28], [12,20,28], [17,14,27], [8,21,29], [13,20,28], [8,9,20,28],
  [18,30], [20,30], [16,18,28], [16,20,28], [22,29], [8,18,30], [8,20,30], [4,18,25,26],
  [17,18,29], [8,22,29], [12,22,28], [8,16,21,28], [17,21,29], [12,22,29], [8,12,22,27], [8,12,22,28],
  [31], [24,27], [24,28], [7,28], [25,27], [8,31], [6,22,29], [4,25,27],
  [25,29], [12,31], [8,25,28], [5,25,28], [15,29], [8,25,29], [8,12,31], [13,7,28],
  [26,27], [16,31], [6,31], [4,26,27], [17,31], [6,7,28], [8,16,31], [8,6,31],
  [17,25,27], [8,25,30], [12,16,31], [14,7,28], [13,26,27], [12,17,31], [8,16,15,27], [8,12,16,31]]

private def base (n : ℕ) : Finset ℕ :=
  (((codes[n]?).getD []).map (fun t => 2^(t/4) + 4^(t%4))).toFinset

set_option maxRecDepth 3000 in
set_option maxHeartbeats 900000 in
private theorem checked : ∀ i : Fin 224, 1 < i.val → i.val ≠ 4 → Good i.val (base i.val) := by
  decide +kernel

private theorem builds (n : ℕ) (hn : 1 < n) (hne : n ≠ 4) : Represented n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 224
    · refine ⟨base n, ?_, checked ⟨n,h⟩ hn hne⟩
      intro x hx
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
      exact ⟨t/4,t%4,rfl⟩
    exact grow n (by omega) fun m hlt hm => ih m hlt (by omega) (by omega)

/-- Every admissible target has a solution with at most floor(log₂ n) terms. -/
theorem logarithmic (n : ℕ) (hn : 1 < n) (hne : n ≠ 4) :
    ∃ s, Valid n s ∧ 2^s.card ≤ n := by
  obtain ⟨s, hs, ht, ha, bound, _⟩ := builds n hn hne
  exact ⟨s, ⟨hs, ht, ha⟩, bound⟩

/-- At most three times the base-ten logarithm, exactly as a power inequality. -/
theorem decimal_bound (n : ℕ) (hn : 3 ≤ n) (hne : n ≠ 4) :
    ∃ s, Valid n s ∧ 10^s.card ≤ n^3 := by
  obtain ⟨s, hs, ht, ha, _, bound⟩ := builds n (by omega) hne
  exact ⟨s, ⟨hs, ht, ha⟩, bound hn⟩

/-- The assertion of OEIS A226806. -/
theorem sun (n : ℕ) (hn : 1 < n) (hne : n ≠ 4) :
    ∃ s, Valid n s := by
  obtain ⟨s, hs, _⟩ := logarithmic n hn hne
  exact ⟨s, hs⟩

private lemma small {n : ℕ} (hn : n ≤ 10) {s : Finset ℕ} (hs : Valid n s) :
    n ≠ 1 ∧ n ≠ 4 ∧ (n = 10 → 3 ≤ s.card) := by
  have cert : ∀ t ∈ ({2,3,5,6,8,9} : Finset ℕ).powerset, Incomparable t →
      (∑ x ∈ t, x) ≠ 1 ∧ (∑ x ∈ t, x) ≠ 4 ∧ ((∑ x ∈ t, x) = 10 → 3 ≤ t.card) := by
    decide +kernel
  obtain ⟨shape, total, anti⟩ := hs
  rw [← total]
  refine cert s (Finset.mem_powerset.mpr ?_) anti
  intro x hx
  have lim : x ≤ n := total ▸ Finset.single_le_sum (f:=id) (fun _ _ => Nat.zero_le _) hx
  obtain ⟨a, b, rfl⟩ := shape x hx
  have ha : a < 4 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) h
    exact (by decide : ¬ (2:ℕ)^4 ≤ 10) (this.trans ((Nat.le_add_right _ _).trans (lim.trans hn)))
  have hb : b < 2 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 4) h
    exact (by decide : ¬ (4:ℕ)^2 ≤ 10) (this.trans ((Nat.le_add_left _ _).trans (lim.trans hn)))
  interval_cases a <;> interval_cases b <;> norm_num at lim ⊢
  omega

/-- The empty sum gives zero. The only omissions among natural numbers are one and four. -/
theorem classification (n : ℕ) : (∃ s, Valid n s) ↔ n ≠ 1 ∧ n ≠ 4 := by
  constructor
  · rintro ⟨s, hs⟩
    by_cases h : n ≤ 10
    · exact ⟨(small h hs).1, (small h hs).2.1⟩
    omega
  · rintro ⟨hne, h4⟩
    by_cases h : n = 0
    · subst n
      exact ⟨∅, by simp [Valid, Incomparable]⟩
    exact sun n (by omega) h4

/-- The factor three in the base-ten logarithmic bound cannot be decreased. -/
theorem ten_minimum : IsLeast {k : ℕ | ∃ s, Valid 10 s ∧ s.card = k} 3 := by
  obtain ⟨s, hs, bound⟩ := decimal_bound 10 (by decide) (by decide)
  have lower {t} (ht : Valid 10 t) : 3 ≤ t.card := (small le_rfl ht).2.2 rfl
  have upper : s.card ≤ 3 := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 10) h
    omega
  refine ⟨⟨s, hs, upper.antisymm (lower hs)⟩, ?_⟩
  rintro k ⟨t, ht, rfl⟩
  exact lower ht

end SunAntichain
