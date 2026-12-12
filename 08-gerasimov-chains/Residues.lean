-- SPDX-License-Identifier: Apache-2.0
-- Credit: @Zamirk, assisted by OpenAI Codex (GPT-6).

import Extensions
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-!
# Powers of two and residue classes of Gerasimov solutions

For every k > 1, each 2-adic valuation from 0 to v₂(k+1) occurs infinitely often.
An odd solution has only prime factors congruent to 1 modulo 4. Thus the residue
classes modulo 4 that occur are 1 for all k, 2 for odd k, and 0 for k ≡ 3 mod 4.
Each class that occurs contains infinitely many solutions.
-/

namespace Gerasimov
variable {k m e : ℕ}

/-- If 2^e divides a solution m, Euler's theorem implies k^m = 1 modulo 2^e. -/
theorem Solution.power_two_divides_add_one (hs : Solution k m) (hd : 2^e ∣ m) : 2^e ∣ k + 1 := by
  cases e with
  | zero => simp
  | succ e =>
    have h2 := (dvd_pow_self 2 e.succ_ne_zero).trans hd
    have hu : ¬ 2 ∣ k := by
      intro hk
      have h := h2.trans hs.2
      have : 2 ∣ k^(m + 1) := hk.trans (dvd_pow_self k m.succ_ne_zero)
      omega
    have hc := (Nat.prime_two.coprime_iff_not_dvd.mpr hu).symm.pow_right (e + 1)
    have he := Nat.ModEq.pow_totient hc
    rw [Nat.totient_prime_pow_succ Nat.prime_two, show 2 - 1 = 1 by decide, mul_one] at he
    have hm : k^m ≡ 1 [MOD 2^(e + 1)] := by
      obtain ⟨u, h⟩ := (pow_dvd_pow 2 (Nat.le_succ e)).trans hd
      rw [h, pow_mul]
      simpa using he.pow u
    have h := (hm.mul_right k).add_right 1
    rw [← pow_succ, one_mul] at h
    exact (h.dvd_iff dvd_rfl).mp (hd.trans hs.2)

/-- The powers of two dividing k+1 are themselves solutions. -/
theorem power_two_solution (hd : 2^e ∣ k + 1) : Solution k (2^e) := by
  cases e with
  | zero => exact ⟨by decide, one_dvd _⟩
  | succ e =>
    have h := dvd_pow_self 2 e.succ_ne_zero
    have ho : Odd (2^(e + 1) + 1) := by rw [Nat.odd_iff]; omega
    exact ⟨Nat.pow_pos (by decide), hd.trans (by simpa using ho.nat_add_dvd_pow_add_pow k 1)⟩

theorem Solution.valuation_bound (hs : Solution k m) :
    m.factorization 2 ≤ (k + 1).factorization 2 :=
  (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero k)).mp
    (hs.power_two_divides_add_one ((Nat.prime_two.pow_dvd_iff_le_factorization hs.1.ne').mpr le_rfl))

/-- The precise 2-adic spectrum. All attainable exponents occur infinitely often. -/
theorem infinite_valuation_iff (hk : 1 < k) (e : ℕ) :
    {m : ℕ | Solution k m ∧ m.factorization 2 = e}.Infinite ↔
      e ≤ (k + 1).factorization 2 := by
  constructor
  · intro h
    obtain ⟨m, hs, rfl⟩ := h.nonempty
    exact hs.valuation_bound
  · intro h
    have hd := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.succ_ne_zero k)).mpr h
    apply (infinite_extensions hk (power_two_solution hd)).mono
    rintro n ⟨hs, hn, he, _⟩
    have hu : 2^(e + 1) ∣ 2^e * (2 * (2^e + 1)) := by
      rw [pow_succ, ← mul_assoc]
      exact dvd_mul_right _ _
    have hl := (Nat.prime_two.pow_dvd_iff_le_factorization hs.1.ne').mp hn
    have hm : ¬ 2^(e + 1) ∣ n := by
      rw [he.dvd_iff hu]
      have hp : 0 < 2^e := Nat.pow_pos (by decide)
      exact Nat.not_dvd_of_pos_of_lt hp (by rw [pow_succ]; omega)
    rw [Nat.prime_two.pow_dvd_iff_le_factorization hs.1.ne'] at hm
    exact ⟨hs, by omega⟩

/-- All prime factors of an odd solution are 1 modulo 4. -/
theorem Solution.prime_mod_four {p : ℕ} (hs : Solution k m) (hm : Odd m)
    (hp : p.Prime) (hd : p ∣ m) : p % 4 = 1 := by
  have := Fact.mk hp
  have h2 : p ≠ 2 := by
    rintro rfl
    exact Nat.not_even_iff_odd.mpr hm (even_iff_two_dvd.mpr hd)
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
  have h := (ZMod.natCast_eq_zero_iff _ _).mpr (hd.trans hs.2)
  push_cast at h
  have he : ((k : ZMod p)^((m + 1) / 2))^2 = -1 := by
    have := Nat.odd_iff.mp hm
    rw [← pow_mul, show (m + 1) / 2 * 2 = m + 1 by omega]
    exact eq_neg_of_add_eq_zero_left h
  have := ZMod.mod_four_ne_three_of_sq_eq_neg_one he
  omega

theorem Solution.odd_mod_four (hs : Solution k m) (hm : Odd m) : m % 4 = 1 := by
  have prod (l : List ℕ) (h : ∀ p ∈ l, p % 4 = 1) : l.prod % 4 = 1 := by
    induction l with
    | nil => rfl
    | cons p t ih =>
      rw [List.prod_cons, Nat.mul_mod, h p (by simp), ih (fun q hq => h q (by simp [hq]))]
  rw [← Nat.prod_primeFactorsList hs.1.ne']
  exact prod _ fun _ h => hs.prime_mod_four hm (Nat.prime_of_mem_primeFactorsList h)
    (Nat.dvd_of_mem_primeFactorsList h)

theorem repeat_residue (hk : 1 < k) (hs : Solution k m) :
    {n : ℕ | Solution k n ∧ n % 4 = m % 4}.Infinite := by
  apply (infinite_extensions hk hs).mono
  rintro n ⟨hn, _, he, _⟩
  have h4 : 4 ∣ m * (2 * (m + 1)) := by
    rw [mul_left_comm]
    exact Nat.mul_dvd_mul_left 2 (Nat.two_dvd_mul_add_one m)
  exact ⟨hn, he.of_dvd h4⟩

/-- Complete classification modulo 4. -/
theorem infinite_mod_four_iff (hk : 1 < k) (r : ℕ) :
    {m : ℕ | Solution k m ∧ m % 4 = r}.Infinite ↔
      r = 1 ∨ (r = 2 ∧ k % 2 = 1) ∨ (r = 0 ∧ k % 4 = 3) := by
  constructor
  · intro h
    obtain ⟨m, hs, rfl⟩ := h.nonempty
    rcases Nat.even_or_odd m with hm | hm
    · have hm2 := even_iff_two_dvd.mp hm
      have h2 := hs.power_two_divides_add_one (e := 1) hm2
      by_cases h4 : 4 ∣ m
      · have := hs.power_two_divides_add_one (e := 2) h4
        omega
      · omega
    · exact Or.inl (hs.odd_mod_four hm)
  · rintro (rfl | ⟨rfl, ho⟩ | ⟨rfl, ho⟩)
    · exact repeat_residue hk (show Solution k 1 from ⟨by decide, one_dvd _⟩)
    · exact repeat_residue hk (power_two_solution (e := 1) (by omega))
    · exact repeat_residue hk (power_two_solution (e := 2) (by omega))

/-- A residue class occurs if and only if it occurs infinitely often. -/
theorem exists_mod_four_iff (hk : 1 < k) (r : ℕ) :
    (∃ m : ℕ, Solution k m ∧ m % 4 = r) ↔
      r = 1 ∨ (r = 2 ∧ k % 2 = 1) ∨ (r = 0 ∧ k % 4 = 3) := by
  rw [← infinite_mod_four_iff hk r]
  constructor
  · rintro ⟨m, hs, rfl⟩
    exact repeat_residue hk hs
  · exact fun h => h.nonempty

end Gerasimov
