import OMAReductions.R_oeis_a339883_R2_H2_R1

-- Credit: @Zamirk, assisted by OpenAI Codex (GPT-6).
/-!
A counterexample to the auxiliary pair assertion oeis-a339883.R2.H2.R1.H2.
The four-term conjecture in A339883 is a separate statement.
Samir Kahvedzic (@Zamirk), assisted by OpenAI Codex (GPT-6).
SPDX-License-Identifier: Apache-2.0
-/
namespace TotientPair

theorem largePrime : Nat.Prime 50187707321 := by
  apply lucas_primality 50187707321 3
  · change (3 : ZMod 50187707321) ^ (50187707320 : ℕ) = 1
    reduce_mod_char
  intro q hq hdiv
  rw [show 50187707321 - 1 = 2^3 * 5 * 19^2 * 47 * 73 * 1013 by decide] at hdiv
  simp only [hq.dvd_mul] at hdiv
  rcases hdiv with (((((h | h) | h) | h) | h) | h)
  all_goals
    try replace h := hq.dvd_of_dvd_pow h
    have e := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h
    subst q
    norm_num only
    reduce_mod_char
    decide +kernel

theorem prime191 : Nat.Prime 191 := by norm_num
theorem prime647 : Nat.Prime 647 := by norm_num
theorem prime2027 : Nat.Prime 2027 := by norm_num
theorem prime27449 : Nat.Prime 27449 := by norm_num
theorem prime137 : Nat.Prime 137 := by norm_num

def Restricted (n : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ n → p % 3 = 2

theorem restricted_prime {q : ℕ} (hq : q.Prime) (hr : q % 3 = 2) : Restricted q := by
  intro p hp h
  rwa [(Nat.prime_dvd_prime_iff_eq hp hq).mp h]

theorem restricted_mul {m n : ℕ} (hm : Restricted m) (hn : Restricted n) :
    Restricted (m*n) := by
  intro p hp h
  exact (hp.dvd_mul.mp h).elim (hm p hp) (hn p hp)

theorem leftFactors : Restricted 6875715902971 := by
  change Restricted (191 * 647 * 2027 * 27449)
  exact restricted_mul (restricted_mul (restricted_mul
    (restricted_prime prime191 rfl) (restricted_prime prime647 rfl))
    (restricted_prime prime2027 rfl)) (restricted_prime prime27449 rfl)

theorem rightFactors : Restricted 6875715902977 := by
  change Restricted (137 * 50187707321)
  exact restricted_mul (restricted_prime prime137 rfl) (restricted_prime largePrime rfl)

theorem leftPhi : Nat.totient 6875715902971 = 6825528195520 := by
  change Nat.totient (191 * 647 * 2027 * 27449) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime (191 * 647 * 2027) 27449),
      Nat.totient_mul (by decide : Nat.Coprime (191 * 647) 2027),
      Nat.totient_mul (by decide : Nat.Coprime 191 647),
      Nat.totient_prime prime191, Nat.totient_prime prime647,
      Nat.totient_prime prime2027, Nat.totient_prime prime27449]

theorem rightPhi : Nat.totient 6875715902977 = 6825528195520 := by
  change Nat.totient (137 * 50187707321) = _
  rw [Nat.totient_mul (by decide : Nat.Coprime 137 50187707321),
      Nat.totient_prime prime137, Nat.totient_prime largePrime]

theorem samePhi : Nat.totient 6875715902971 = Nat.totient (6875715902971 + 6) :=
  leftPhi.trans rightPhi.symm

/-- The witness cannot produce a four-term progression starting here. -/
theorem thirdDifferent :
    Nat.totient (6875715902971 + 12) ≠ Nat.totient 6875715902971 := by
  intro heq
  have hd : 3 ∣ Nat.totient (6875715902971 + 12) := by
    apply dvd_trans _ (Nat.totient_dvd_of_dvd (by decide : 31 ∣ 6875715902971 + 12))
    rw [Nat.totient_prime (by norm_num : Nat.Prime 31)]
    decide
  rw [heq, leftPhi] at hd
  exact (by decide : ¬ 3 ∣ 6825528195520) hd

end TotientPair

open TotientPair in
theorem OMA.disproof : ¬ (OMA.R_oeis_a339883_R2_H2_R1.H2) := by
  intro h
  exact h 6875715902971 ⟨3437857951485, rfl⟩ (by decide) (by decide)
    leftFactors rightFactors samePhi
