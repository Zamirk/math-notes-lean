import Pandigital.Families
import Pandigital.Carry

/-!
# Multiplication by three in base 3m + 1

Use the first triple as the special triple. Its three labels, together
with the last label, appear at fixed positions. The other labels have
three independent orderings. All choices use the same carry sequence.
-/

namespace Pandigital
namespace One

variable {m : ℕ}

/-- An input digit and its output, with positions counted from the units end.
The order is C₀, ordinary C's, A₀, first ordinary B, B₀, m, first ordinary A,
then alternating ordinary B's and A's. -/
private def column (m : ℕ) (s : Triple (m-1)) (i : ℕ) : ℕ × ℕ :=
  if i = 0 then (2*m+1, 1)
  else if i < m then (2*m+2 + atN s.2.2 (i-1), 3 * atN s.2.2 (i-1) + 6)
  else if i = m then (0, 2)
  else if i = m+1 then (m+2 + atN s.2.1 0, 3 * atN s.2.1 0 + 5)
  else if i = m+2 then (m+1, 3)
  else if i = m+3 then (m, 0)
  else if (i-m) % 2 = 0 then
    (1 + atN s.1 ((i-m-4)/2), 3 * atN s.1 ((i-m-4)/2) + 4)
  else
    (m+2 + atN s.2.1 ((i-m-3)/2), 3 * atN s.2.1 ((i-m-3)/2) + 5)

private def carry (m i : ℕ) : ℕ :=
  if i = 0 then 0
  else if i ≤ m then 2
  else if i = m+1 then 0
  else if i ≤ m+3 then 1
  else if (i-m) % 2 = 0 then 1 else 0

/-- Each slot for an ordinary label is fixed independently of the ordering. -/
private theorem slotA {j : ℕ} (hj : j < m-1) :
    ∃ i < 3*m+1, ∀ s : Triple (m-1),
      column m s i = (1 + atN s.1 j, 3 * atN s.1 j + 4) := by
  refine ⟨m+4+2*j, by omega, fun s => ?_⟩
  unfold column
  split_ifs <;> first | omega | rw [show (m+4+2*j-m-4)/2 = j by omega]

private theorem slotB {j : ℕ} (hj : j < m-1) :
    ∃ i < 3*m+1, ∀ s : Triple (m-1),
      column m s i = (m+2 + atN s.2.1 j, 3 * atN s.2.1 j + 5) := by
  by_cases h : j = 0
  · subst j
    refine ⟨m+1, by omega, fun s => ?_⟩
    unfold column
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
  · refine ⟨m+3+2*j, by omega, fun s => ?_⟩
    unfold column
    split_ifs <;> first | omega | rw [show (m+3+2*j-m-3)/2 = j by omega]

private theorem slotC {j : ℕ} (hj : j < m-1) :
    ∃ i < 3*m+1, ∀ s : Triple (m-1),
      column m s i = (2*m+2 + atN s.2.2 j, 3 * atN s.2.2 j + 6) := by
  refine ⟨j+1, by omega, fun s => ?_⟩
  unfold column
  rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel]

private theorem step (hm : 4 ≤ m) (s : Triple (m-1)) (i : ℕ) :
    3 * (column m s i).1 + carry m i =
      (column m s i).2 + (3*m+1) * carry m (i+1) := by
  simp only [column, carry, Nat.succ_ne_zero, if_false]
  split_ifs <;> first | contradiction | omega

/-- The four exceptional columns, all independent of the permutations. -/
private theorem special (hm : 4 ≤ m) (s : Triple (m-1)) :
    column m s 0 = (2*m+1, 1) ∧ column m s m = (0, 2) ∧
    column m s (m+2) = (m+1, 3) ∧ column m s (m+3) = (m, 0) := by
  simp [column, show m ≠ 0 by omega]

/-- The three ordinary input intervals and four exceptional digits cover the base. -/
private theorem inputs (hm : 4 ≤ m) (s : Triple (m-1)) (v : ℕ) (hv : v < 3*m+1) :
    ∃ i < 3*m+1, (column m s i).1 = v := by
  obtain ⟨hc, ha, hb, ht⟩ := special hm s
  by_cases h : v = 0
  · exact ⟨m, by omega, by rw [ha, h]⟩
  by_cases h₁ : v < m
  · obtain ⟨j, hj, he⟩ := atN_onto s.1 (show v-1 < m-1 by omega)
    obtain ⟨i, hi, hcol⟩ := slotA hj
    exact ⟨i, hi, by rw [hcol, he]; omega⟩
  by_cases h₂ : v = m
  · exact ⟨m+3, by omega, by rw [ht, h₂]⟩
  by_cases h₃ : v = m+1
  · exact ⟨m+2, by omega, by rw [hb, h₃]⟩
  by_cases h₄ : v ≤ 2*m
  · obtain ⟨j, hj, he⟩ := atN_onto s.2.1 (show v-(m+2) < m-1 by omega)
    obtain ⟨i, hi, hcol⟩ := slotB hj
    exact ⟨i, hi, by rw [hcol, he]; omega⟩
  by_cases h₅ : v = 2*m+1
  · exact ⟨0, by omega, by rw [hc, h₅]⟩
  obtain ⟨j, hj, he⟩ := atN_onto s.2.2 (show v-(2*m+2) < m-1 by omega)
  obtain ⟨i, hi, hcol⟩ := slotC hj
  exact ⟨i, hi, by rw [hcol, he]; omega⟩

/-- After outputs 0, 1, 2 and 3, the ordinary columns give three residue classes. -/
private theorem outputs (hm : 4 ≤ m) (s : Triple (m-1)) (v : ℕ) (hv : v < 3*m+1) :
    ∃ i < 3*m+1, (column m s i).2 = v := by
  obtain ⟨hc, ha, hb, ht⟩ := special hm s
  by_cases h : v < 4
  · rcases (show v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 by omega) with h|h|h|h
    · exact ⟨m+3, by omega, by rw [ht, h]⟩
    · exact ⟨0, by omega, by rw [hc, h]⟩
    · exact ⟨m, by omega, by rw [ha, h]⟩
    · exact ⟨m+2, by omega, by rw [hb, h]⟩
  have hn : (v-4)/3 < m-1 := by omega
  by_cases h₁ : v % 3 = 1
  · obtain ⟨j, hj, he⟩ := atN_onto s.1 hn
    obtain ⟨i, hi, hcol⟩ := slotA hj
    exact ⟨i, hi, by rw [hcol, he]; omega⟩
  by_cases h₂ : v % 3 = 2
  · obtain ⟨j, hj, he⟩ := atN_onto s.2.1 hn
    obtain ⟨i, hi, hcol⟩ := slotB hj
    exact ⟨i, hi, by rw [hcol, he]; omega⟩
  obtain ⟨j, hj, he⟩ := atN_onto s.2.2 hn
  obtain ⟨i, hi, hcol⟩ := slotC hj
  exact ⟨i, hi, by rw [hcol, he]; omega⟩

private theorem recover (s t : Triple (m-1))
    (h : ∀ i, i < 3*m+1 → (column m s i).1 = (column m t i).1) : s = t := by
  refine Prod.ext (atN_ext ?_) (Prod.ext (atN_ext ?_) (atN_ext ?_))
  · intro j hj
    obtain ⟨i, hi, hc⟩ := slotA hj
    have e := h i hi
    rw [hc, hc] at e
    omega
  · intro j hj
    obtain ⟨i, hi, hc⟩ := slotB hj
    have e := h i hi
    rw [hc, hc] at e
    omega
  · intro j hj
    obtain ⟨i, hi, hc⟩ := slotC hj
    have e := h i hi
    rw [hc, hc] at e
    omega

/-- Every triple of permutations determines a distinct valid pair. -/
theorem lower_bound (hm : 4 ≤ m) :
    Fintype.card (Triple (m-1)) ≤ (pairs (3*m+1) 3 1).ncard := by
  refine count_carries (fun s i => (column m s i).1) (fun s i => (column m s i).2)
    (fun _ => carry m) (inputs hm) (outputs hm) (fun _ => rfl) ?_
    (fun s i _ => step hm s i) recover
  intro _
  unfold carry
  split_ifs <;> first | rfl | contradiction | omega

end One

/-- In base 3m+1, at least ((m−1)!)³ pairs yield the ratio three. -/
theorem one_case {m : ℕ} (hm : 4 ≤ m) : 3*m+1 < (pairs (3*m+1) 3 1).ncard :=
  lt_of_lt_of_le (lt_trans (by omega) (triple_large hm)) (One.lower_bound hm)

end Pandigital
