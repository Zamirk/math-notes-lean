import Pandigital.RatioBound

/-!
# Explicit witnesses in bases 4 through 11

Each row lists the input and output words with the most significant digit
first. Every table is checked inside the Lean kernel. The general argument
below turns a successful check into a lower bound for the set of pairs.
-/

namespace Pandigital

/-- Evaluate a list of digits starting with the units position. -/
private def readDigits (b : ℕ) (w : List ℕ) : ℕ :=
  w.foldr (fun d v => d + b * v) 0

private lemma readDigits_sum (b : ℕ) {n : ℕ} (f : Fin n → ℕ) :
    readDigits b (List.ofFn f) = ∑ i : Fin n, f i * b ^ i.val := by
  induction n with
  | zero => simp [readDigits]
  | succ n ih =>
    rw [List.ofFn_succ, show ∀ d l, readDigits b (d :: l) = d + b * readDigits b l from
      fun _ _ => rfl, ih, Fin.sum_univ_succ, Finset.mul_sum]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring

private def complete (b : ℕ) (digits : List ℕ) : Bool :=
  digits.length == b && digits.all (fun d => decide (d < b)) &&
    (List.range b).all digits.contains

/-- A list of length b with entries in range and covering the whole range
specifies a permutation, since a surjective self-map of Fin b is injective. -/
private lemma as_word (b : ℕ) (digits : List ℕ) (h : complete b digits = true) :
    ∃ w : Word b, value w = readDigits b digits := by
  simp only [complete, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    decide_eq_true_eq, List.contains_iff_mem, List.mem_range] at h
  obtain ⟨⟨hl,hu⟩,hc⟩ := h
  subst b
  let f : Fin digits.length → Fin digits.length :=
    fun i => ⟨digits.get i, hu _ (digits.get_mem i)⟩
  have hf : Function.Surjective f := by
    intro d
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp (hc d.val d.isLt)
    exact ⟨i, Fin.ext hi⟩
  refine ⟨Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr hf, hf⟩, ?_⟩
  change (∑ i : Fin digits.length, digits.get i * digits.length ^ i.val) = _
  rw [← readDigits_sum, List.ofFn_get]

private abbrev DigitPair := List ℕ × List ℕ

private def input (b : ℕ) (w : DigitPair) := readDigits b w.1.reverse

private def validPair (b n : ℕ) (w : DigitPair) : Bool :=
  complete b w.1.reverse && complete b w.2.reverse &&
    readDigits b w.2.reverse == n * input b w

/-- Count distinct input values in the image of the first projection.
No assumptions about the completeness of the tables are needed. -/
private lemma witness_bound (b n : ℕ) (rows : List DigitPair)
    (test : b < rows.length ∧ rows.all (validPair b n) = true ∧
      (rows.map (input b)).Nodup) : b < (pairs b n 1).ncard := by
  obtain ⟨hl,h,hd⟩ := test
  let proj (p : Word b × Word b) := value p.1
  have hs : (↑(rows.map (input b)).toFinset : Set ℕ) ⊆ proj '' pairs b n 1 := by
    intro x hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
    have ht := List.all_eq_true.mp h w hw
    simp only [validPair, Bool.and_eq_true, beq_iff_eq] at ht
    obtain ⟨⟨hx,hy⟩,he⟩ := ht
    obtain ⟨u,hu⟩ := as_word _ _ hx
    obtain ⟨v,hv⟩ := as_word _ _ hy
    refine ⟨(u,v), ?_, hu⟩
    change 1 * value v = n * value u
    rw [one_mul, hv, hu]
    exact he
  calc
    b < (↑(rows.map (input b)).toFinset : Set ℕ).ncard := by
      rwa [Set.ncard_coe_finset, List.toFinset_card_of_nodup hd, List.length_map]
    _ ≤ (proj '' pairs b n 1).ncard := Set.ncard_le_ncard hs
    _ ≤ _ := Set.ncard_image_le

private def base4 : List DigitPair :=
  [([0,1,2,3], [0,3,1,2]),
   ([0,2,1,3], [1,0,3,2]),
   ([0,3,1,2], [1,2,3,0]),
   ([0,3,2,1], [1,3,0,2]),
   ([1,0,3,2], [2,1,3,0])]

theorem four : 4 < (pairs 4 2 1).ncard :=
  witness_bound 4 2 base4 (by decide +kernel)

private def base5 : List DigitPair :=
  [([0,1,2,3,4], [0,4,3,1,2]),
   ([0,1,4,2,3], [1,0,3,2,4]),
   ([0,2,1,4,3], [1,2,0,3,4]),
   ([0,4,3,2,1], [2,4,0,1,3]),
   ([1,0,4,3,2], [3,2,4,0,1]),
   ([1,2,3,4,0], [4,3,1,2,0])]

private theorem bound5 : 5 < (pairs 5 3 1).ncard :=
  witness_bound 5 3 base5 (by decide +kernel)

private def base6 : List DigitPair :=
  [([0,1,2,3,4,5], [0,4,1,5,2,3]),
   ([0,1,2,4,3,5], [0,4,2,1,5,3]),
   ([0,1,2,5,4,3], [0,4,2,5,1,3]),
   ([0,1,3,4,2,5], [0,4,5,1,2,3]),
   ([0,1,4,2,5,3], [0,5,1,2,4,3]),
   ([0,1,4,3,2,5], [0,5,1,4,2,3]),
   ([0,1,4,5,2,3], [0,5,2,4,1,3])]

private theorem bound6 : 6 < (pairs 6 3 1).ncard :=
  witness_bound 6 3 base6 (by decide +kernel)

private def base7 : List DigitPair :=
  [([0,1,2,5,6,4,3], [0,4,1,3,5,6,2]),
   ([0,1,2,6,5,3,4], [0,4,1,6,2,3,5]),
   ([0,1,3,2,6,5,4], [0,4,3,1,6,2,5]),
   ([0,1,4,2,5,6,3], [0,4,6,1,3,5,2]),
   ([0,1,5,3,4,2,6], [0,5,2,3,6,1,4]),
   ([0,1,5,4,3,2,6], [0,5,2,6,3,1,4]),
   ([0,2,3,6,5,4,1], [1,0,4,6,2,5,3]),
   ([0,2,4,3,1,5,6], [1,0,6,2,5,3,4])]

private theorem bound7 : 7 < (pairs 7 3 1).ncard :=
  witness_bound 7 3 base7 (by decide +kernel)

private def base8 : List DigitPair :=
  [([0,1,2,3,4,5,6,7], [0,3,7,2,6,1,4,5]),
   ([0,1,2,3,4,6,5,7], [0,3,7,2,6,4,1,5]),
   ([0,1,3,5,6,2,4,7], [0,4,3,1,2,7,6,5]),
   ([0,1,3,5,7,2,4,6], [0,4,3,1,5,7,6,2]),
   ([0,1,3,6,2,4,5,7], [0,4,3,2,7,6,1,5]),
   ([0,1,3,7,2,4,5,6], [0,4,3,5,7,6,1,2]),
   ([0,1,4,3,5,7,6,2], [0,4,5,3,1,7,2,6]),
   ([0,1,4,3,7,5,6,2], [0,4,5,3,7,1,2,6]),
   ([0,1,4,5,6,2,3,7], [0,4,6,1,2,7,3,5])]

private theorem bound8 : 8 < (pairs 8 3 1).ncard :=
  witness_bound 8 3 base8 (by decide +kernel)

private def base9 : List DigitPair :=
  [([0,1,2,3,4,5,6,7,8], [0,3,7,1,4,8,2,5,6]),
   ([0,1,2,3,4,5,7,6,8], [0,3,7,1,4,8,5,2,6]),
   ([0,1,2,3,4,6,7,5,8], [0,3,7,1,5,2,4,8,6]),
   ([0,1,2,3,4,6,8,7,5], [0,3,7,1,5,2,8,4,6]),
   ([0,1,2,3,4,7,5,6,8], [0,3,7,1,5,4,8,2,6]),
   ([0,1,2,3,4,8,6,7,5], [0,3,7,1,5,8,2,4,6]),
   ([0,1,2,3,5,6,7,4,8], [0,3,7,1,8,2,4,5,6]),
   ([0,1,2,3,5,7,4,6,8], [0,3,7,1,8,4,5,2,6]),
   ([0,1,2,3,6,4,5,7,8], [0,3,7,2,1,4,8,5,6]),
   ([0,1,2,3,6,4,7,5,8], [0,3,7,2,1,5,4,8,6])]

private theorem bound9 : 9 < (pairs 9 3 1).ncard :=
  witness_bound 9 3 base9 (by decide +kernel)

private def base10 : List DigitPair :=
  [([0,1,2,3,7,4,8,9,6,5], [0,3,7,1,2,4,6,8,9,5]),
   ([0,1,2,3,7,4,9,8,5,6], [0,3,7,1,2,4,9,5,6,8]),
   ([0,1,2,3,7,5,4,9,8,6], [0,3,7,1,2,6,4,9,5,8]),
   ([0,1,2,3,7,6,4,8,9,5], [0,3,7,1,2,9,4,6,8,5]),
   ([0,1,2,3,8,4,9,7,5,6], [0,3,7,1,5,4,9,2,6,8]),
   ([0,1,2,3,8,5,4,9,7,6], [0,3,7,1,5,6,4,9,2,8]),
   ([0,1,2,3,8,7,4,9,6,5], [0,3,7,1,6,2,4,8,9,5]),
   ([0,1,2,3,8,7,6,4,9,5], [0,3,7,1,6,2,9,4,8,5]),
   ([0,1,2,3,8,9,4,7,6,5], [0,3,7,1,6,8,4,2,9,5]),
   ([0,1,2,3,8,9,6,4,7,5], [0,3,7,1,6,8,9,4,2,5]),
   ([0,1,2,3,9,4,8,7,6,5], [0,3,7,1,8,4,6,2,9,5])]

private theorem bound10 : 10 < (pairs 10 3 1).ncard :=
  witness_bound 10 3 base10 (by decide +kernel)

private def base11 : List DigitPair :=
  [([0,1,2,3,4,5,6,7,8,9,10], [0,3,6,10,2,5,9,1,4,7,8]),
   ([0,1,2,3,4,5,6,7,9,8,10], [0,3,6,10,2,5,9,1,7,4,8]),
   ([0,1,2,3,4,5,6,8,7,9,10], [0,3,6,10,2,5,9,4,1,7,8]),
   ([0,1,2,3,4,5,6,8,9,7,10], [0,3,6,10,2,5,9,4,7,1,8]),
   ([0,1,2,3,4,5,6,9,7,8,10], [0,3,6,10,2,5,9,7,1,4,8]),
   ([0,1,2,3,4,5,6,9,8,7,10], [0,3,6,10,2,5,9,7,4,1,8]),
   ([0,1,2,3,5,4,6,7,8,9,10], [0,3,6,10,5,2,9,1,4,7,8]),
   ([0,1,2,3,5,4,6,7,9,8,10], [0,3,6,10,5,2,9,1,7,4,8]),
   ([0,1,2,3,5,4,6,8,7,9,10], [0,3,6,10,5,2,9,4,1,7,8]),
   ([0,1,2,3,5,4,6,8,9,7,10], [0,3,6,10,5,2,9,4,7,1,8]),
   ([0,1,2,3,5,4,6,9,7,8,10], [0,3,6,10,5,2,9,7,1,4,8]),
   ([0,1,2,3,5,4,6,9,8,7,10], [0,3,6,10,5,2,9,7,4,1,8])]

private theorem bound11 : 11 < (pairs 11 3 1).ncard :=
  witness_bound 11 3 base11 (by decide +kernel)

/-- Each base in this range has at least b + 1 pairs with ratio three. -/
theorem five_to_eleven {b : ℕ} (h : 5 ≤ b) (h' : b ≤ 11) :
    b < (pairs b 3 1).ncard := by
  have cases : b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 ∨ b = 11 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact bound5
  · exact bound6
  · exact bound7
  · exact bound8
  · exact bound9
  · exact bound10
  · exact bound11

end Pandigital
