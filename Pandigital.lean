import Pandigital.Small
import Pandigital.Zero
import Pandigital.One
import Pandigital.Two

/-!
# MathOverflow 176028, Question 2

We compare ratios through their positive integer numerators and denominators.
Leading zeros are permitted. Digits are indexed from the units position.
Source: https://mathoverflow.net/questions/176028
-/

namespace Pandigital

/-- A positive fraction in the strict interval (1,b). -/
def Allowed (b n d : ℕ) : Prop := 0 < d ∧ d < n ∧ n < b*d

/-- Maximality among all eligible rational ratios, including integral ratios. -/
def Maximizes (b n d : ℕ) : Prop :=
  Allowed b n d ∧ ∀ a c : ℕ, Allowed b a c → (pairs b a c).ncard ≤ (pairs b n d).ncard

/-- Multiplication by three alone gives at least b + 1 pairs from base 5 onward. -/
theorem tripling {b : ℕ} (h : 5 ≤ b) : b < (pairs b 3 1).ncard := by
  by_cases hs : b ≤ 11
  · exact five_to_eleven h hs
  have hm : 4 ≤ b / 3 := by omega
  rcases show b = 3*(b/3) ∨ b = 3*(b/3)+1 ∨ b = 3*(b/3)+2 by omega with e | e | e
  · exact e.symm ▸ zero_case hm
  · exact e.symm ▸ one_case hm
  · exact e.symm ▸ two_case hm

/-- One explicit competing numerator, with denominator one. -/
def competitor (b : ℕ) : ℕ := if b = 4 then 2 else 3

theorem beats_proposal {b : ℕ} (hb : 4 ≤ b) :
    Allowed b (num b) (den b) ∧ Allowed b (competitor b) 1 ∧
    (pairs b (num b) (den b)).ncard < (pairs b (competitor b) 1).ncard := by
  have h : 3 ≤ b := by omega
  refine ⟨⟨den_pos h, ratio_range h⟩, ?_, lt_of_le_of_lt (ratio_bound h) ?_⟩
  · unfold Allowed competitor
    split <;> omega
  · by_cases he : b = 4
    · subst b
      exact four
    · rw [competitor, if_neg he]
      exact tripling (by omega)

/-- The proposed ratio fails to maximize the number of ordered pairs in every base b ≥ 4. -/
theorem not_maximal {b : ℕ} (hb : 4 ≤ b) : ¬ Maximizes b (num b) (den b) := by
  obtain ⟨_, ha, hlt⟩ := beats_proposal hb
  exact fun h => (not_le_of_gt hlt) (h.2 _ _ ha)

end Pandigital
