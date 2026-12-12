import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Tactic.ReduceModChar
import Mathlib.Data.Nat.Totient
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum

-- SPDX-License-Identifier: Apache-2.0
-- H2 extracted verbatim from @josephabickel's reduction. See ATTRIBUTION.md.
-- This standalone module retains only H2 and uses targeted Mathlib imports.
namespace OMA.R_oeis_a339883_R2_H2_R1

def H2 : Prop :=
  ∀ m : ℕ, Odd m → 1000 < m → ¬ 3 ∣ m →
    (∀ p : ℕ, p.Prime → p ∣ m → p % 3 = 2) →
    (∀ p : ℕ, p.Prime → p ∣ (m + 6) → p % 3 = 2) →
      Nat.totient m ≠ Nat.totient (m + 6)

end OMA.R_oeis_a339883_R2_H2_R1
