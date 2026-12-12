-- SPDX-License-Identifier: Apache-2.0
-- Credit: @Zamirk, assisted by OpenAI Codex (GPT-6).

import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Multiplicity
import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Prime extensions of Gerasimov's congruence

For a fixed base k > 1 a solution is a positive m with m ∣ k^(m+1) + 1.
We characterize all primes q giving another solution mq, including 2 and repeated
primes. For a fresh odd prime the conditions are q ∣ k^(m+1)+1 and ord_m(k) ∣ q−1.
The full criterion uses mq ∣ k^(m+1)+1 and ord_m(−k) ∣ q−1. We construct
an infinite chain from every solution by choosing q with ord_q(k) = 2(m+1).
After r steps the multiplier is squarefree with exactly r prime factors, all
congruent to 1 modulo 2(m+1) for the starting solution m.

The chain question comes from Jinyuan Wang's comment at https://oeis.org/A329168 .
This result uses the primitive-order choice. Arbitrary choices can fail, as noted at
https://github.com/lefttosolve2/open-math-agents/pull/49714 .

The proof gives the needed case of the Bang–Zsigmondy theorem directly. It draws on
the formalizations by @npnelson and @artnoage
https://github.com/lefttosolve2/open-math-agents/pull/51219
https://github.com/lefttosolve2/open-math-agents/pull/43134
https://github.com/lefttosolve2/open-math-agents/pull/42830
and the cyclotomic valuation argument by @sebastianbachmaier
https://github.com/lefttosolve2/open-math-agents/blob/a9f5413c23e85b434e880f237d5d7141d302729b/proofs/Erdos977.erdos_977.variants.schinzel.lean .
-/

namespace Gerasimov
open Polynomial

private noncomputable def size (n a : ℕ) := (eval (a : ℤ) (cyclotomic n ℤ)).natAbs

private lemma root_of_dvd {a n q : ℕ} (h : q ∣ size n a) :
    IsRoot (cyclotomic n (ZMod q)) (a : ZMod q) := by
  have he := cyclotomic.eval_apply (a : ℤ) n (Int.castRingHom (ZMod q))
  simp [eq_intCast] at he
  rw [IsRoot.def, he, ZMod.intCast_zmod_eq_zero_iff_dvd]
  exact Int.natCast_dvd.mpr h

/-- An odd prime factor of the index has multiplicity at most one. -/
private lemma no_odd_square {k n q : ℕ} (hk : 1 < k) (hn : 0 < n)
    (hq : q.Prime) (ho : Odd q) (hd : q ∣ n) : ¬ q * q ∣ size n k := by
  intro h
  let a : ℤ := k
  let C := eval a (cyclotomic n ℤ)
  have hc : (q : ℤ)^2 ∣ C := by rw [sq, ← Nat.cast_mul]; exact Int.natCast_dvd.mpr h
  obtain ⟨s, hs⟩ := hd
  rw [mul_comm] at hs
  have hs0 := Nat.pos_of_mul_pos_right (hs ▸ hn : 0 < s * q)
  have ht : s ∈ n.properDivisors := Nat.mem_properDivisors.mpr
    ⟨⟨q, hs⟩, hs.symm ▸ lt_mul_right hs0 hq.one_lt⟩
  have hd : (a^s - 1) * C ∣ (a^s)^q - 1 := by
    rw [← pow_mul, ← hs]
    simpa [C] using eval_dvd (x := a)
      (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ ht)
  have ha : 1 < a := by simpa [a] using hk
  have hg := hd
  rw [← mul_geom_sum (a^s), mul_dvd_mul_iff_left (sub_ne_zero.mpr
    (one_lt_pow₀ ha hs0.ne').ne')] at hg
  have := Fact.mk hq
  -- In characteristic q, x^q = 1 gives x = 1 for x = a^s.
  have hf : (q : ℤ) ∣ a^s - 1 := by
    have hqC := (dvd_pow_self _ two_ne_zero).trans hc
    have hw := (hqC.trans (dvd_mul_left C (a^s - 1))).trans hd
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hw ⊢
    push_cast at hw ⊢
    rwa [ZMod.pow_card] at hw
  have hq' : Prime (q : ℤ) := Int.prime_iff_natAbs_prime.mpr hq
  have he := emultiplicity_geom_sum₂_eq_one hq' ho hf
    (fun h => hq'.not_dvd_one (by simpa using dvd_sub h hf))
  apply ((emultiplicity_eq_coe (n := 1)).mp he).2
  simpa using hc.trans hg

/-- In characteristic two, a root of Φ_{2d} would have order d when d is odd. -/
private lemma even_size {d a : ℕ} (hd : Odd d) (h : 2 ∣ size (2 * d) a) : d = 1 := by
  have hn : ¬ 2 ∣ d := by rwa [← even_iff_two_dvd, Nat.not_even_iff_odd]
  have : NeZero (d : ZMod 2) := ⟨by rwa [ne_eq, ZMod.natCast_eq_zero_iff]⟩
  have hr : IsPrimitiveRoot (a : ZMod 2) d := by
    apply (isRoot_cyclotomic_prime_pow_mul_iff_of_charP (k := 1) (p := 2)).mp
    rw [pow_one]
    exact root_of_dvd h
  exact Nat.eq_one_of_dvd_one (hr.eq_orderOf.symm ▸
    ZMod.orderOf_dvd_card_sub_one (hr.ne_zero hd.pos.ne'))

private lemma odd_index {d a : ℕ} (hd : Odd d) (ha : 3 ≤ a) (hone : d = 1 → IsSquare a) :
    ∃ q : ℕ, q.Prime ∧ IsPrimitiveRoot (a : ZMod q) (2 * d) := by
  let N := size (2 * d) a
  have hd0 := hd.pos
  have hn : 1 < 2 * d := by omega
  have big : d < N := by
    have h := Nat.coprime_two_left.mpr hd
    have h1 := Nat.le_of_dvd (Nat.sub_pos_of_lt
      (one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (Nat.totient_pos.mpr hd0).ne'))
      (Nat.ModEq.pow_totient h).symm.dvd'
    have hc := sub_one_pow_totient_lt_natAbs_cyclotomic_eval hn (show a ≠ 1 by omega)
    rw [Nat.totient_mul h, Nat.totient_two, one_mul] at hc
    exact lt_trans (show d < 2^d.totient by omega)
      (lt_of_le_of_lt (Nat.pow_le_pow_left (by omega) _) hc)
  have at_one (h : d = 1) : N = a + 1 := by
    unfold N size
    rw [h, mul_one, cyclotomic_two, eval_add, eval_X, eval_one, ← Nat.cast_add_one,
      Int.natAbs_natCast]
  obtain ⟨q, hq, hqN, hqn⟩ : ∃ q : ℕ, q.Prime ∧ q ∣ N ∧ ¬ q ∣ 2 * d := by
    by_contra! h
    have hs : Squarefree N := by
      apply Nat.squarefree_iff_prime_squarefree.mpr
      intro p hp hh
      have hpN := dvd_of_mul_right_dvd hh
      by_cases h2 : p = 2
      · subst p
        have he := even_size hd hpN
        obtain ⟨x, hx⟩ := IsSquare.exists_sq a (hone he)
        rw [at_one he, hx] at hh
        change 4 ∣ x^2 + 1 at hh
        rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.pow_mod] at hh
        have := Nat.mod_lt x (by decide : 0 < 4)
        interval_cases x % 4 <;> contradiction
      exact no_odd_square (by omega : 1 < a) hn.pos hp (hp.odd_of_ne_two h2) (h p hp hpN) hh
    have hdvd : N ∣ 2 * d := by
      rw [← Nat.prod_primeFactors_of_squarefree hs, Nat.prod_primeFactors_dvd_iff hn.pos.ne']
      intro p hp
      obtain ⟨hp, hdp, _⟩ := Nat.mem_primeFactors.mp hp
      exact hp.mem_primeFactors (h p hp hdp) hn.pos.ne'
    by_cases h2 : 2 ∣ N
    · have he := even_size hd h2
      have := Nat.le_of_dvd hn.pos hdvd
      have := at_one he
      omega
    exact (Nat.not_dvd_of_pos_of_lt hd0 big)
      ((Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm.dvd_of_dvd_mul_left hdvd)
  have := Fact.mk hq
  have : NeZero (↑(2 * d : ℕ) : ZMod q) := ⟨by rwa [ne_eq, ZMod.natCast_eq_zero_iff]⟩
  exact ⟨q, hq, isRoot_cyclotomic_iff.mp (root_of_dvd hqN)⟩

/-- Halving an even exponent squares the base. The order doubles back on lifting. -/
private lemma primitive {n k : ℕ} (hn : 0 < n) (hk : 1 < k)
    (h2 : k = 2 → Even n) (h1 : n = 1 → IsSquare k) :
    ∃ q : ℕ, q.Prime ∧ IsPrimitiveRoot (k : ZMod q) (2 * n) := by
  induction n using Nat.strong_induction_on generalizing k with
  | h n ih =>
    rcases Nat.even_or_odd n with hen | hon
    · obtain ⟨d, rfl⟩ := hen
      obtain ⟨q, hq, hr⟩ := ih d (by omega) (k := k^2) (by omega) (by nlinarith)
        (fun h => by exfalso; nlinarith) (fun _ => IsSquare.sq _)
      push_cast at hr
      have ht : 2 ∣ orderOf (k : ZMod q) :=
        (show 2 ∣ 2 * d from ⟨d, rfl⟩).trans (hr.eq_orderOf ▸ orderOf_pow_dvd 2)
      have he : 2 * (d + d) = orderOf (k : ZMod q) := by
        rw [← two_mul d, hr.eq_orderOf, orderOf_pow_of_dvd (by decide) ht, Nat.mul_div_cancel' ht]
      exact ⟨q, hq, by rw [he]; exact IsPrimitiveRoot.orderOf _⟩
    · have : k ≠ 2 := fun h => Nat.not_even_iff_odd.mpr hon (h2 h)
      exact odd_index hon (by omega) h1

/-- Positive solutions of Gerasimov's congruence in base k. -/
def Solution (k m : ℕ) : Prop := 0 < m ∧ m ∣ k^(m + 1) + 1

private lemma mod_iff (k m n : ℕ) : m ∣ k^n + 1 ↔ (k : ZMod m)^n = -1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  exact eq_neg_iff_add_eq_zero.symm

/-- For an arbitrary multiplier t, the old modulus survives exactly when
(-k)^(t-1) = 1 modulo m. Negating the base handles even multipliers as well. -/
theorem old_modulus_iff {k m t : ℕ} (hs : Solution k m) (ht : 0 < t) :
    m ∣ k^(m * t + 1) + 1 ↔ orderOf (-(k : ZMod m)) ∣ t - 1 := by
  rw [mod_iff, orderOf_dvd_iff_pow_eq_one]
  have he : (k : ZMod m)^(m * t + 1) * (-(k : ZMod m))^(t - 1) = -1 := by
    rw [neg_pow, mul_left_comm, ← pow_add, show m * t + 1 + (t - 1) = (m + 1) * t by
      rw [Nat.add_mul, one_mul]; omega, pow_mul, (mod_iff k m _).mp hs.2, ← pow_add]
    exact (show Odd (t - 1 + t) from ⟨t - 1, by omega⟩).neg_one_pow
  constructor
  · intro h
    rwa [h, neg_mul, one_mul, neg_inj] at he
  · intro h
    rwa [h, mul_one] at he

/-- If q already divides m, lift x = (-k)^(q-1) from x = 1 modulo m to x^m = 1
modulo m² via the geometric sum. Since mq divides m², this checks the extra copy of q. -/
private lemma repeated_prime {k m q : ℕ} (hq : q.Prime) (hd : q ∣ m)
    (ho : orderOf (-(k : ZMod m)) ∣ q - 1) :
    m * q ∣ k^(m * q + 1) + 1 ↔ m * q ∣ k^(m + 1) + 1 := by
  have he : Even ((q - 1) * m) := by
    by_cases h2 : q = 2
    · subst q
      exact (even_iff_two_dvd.mpr hd).mul_left _
    have := Nat.odd_iff.mp (hq.odd_of_ne_two h2)
    exact (show Even (q - 1) by rw [Nat.even_iff]; omega).mul_right _
  have hx : (m : ℤ) ∣ (-(k : ℤ))^(q - 1) - 1 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [orderOf_dvd_iff_pow_eq_one.mp ho, sub_self]
  have hs : (m : ℤ) * m ∣ ((-(k : ℤ))^(q - 1))^m - 1 := by
    rw [← mul_geom_sum]
    exact mul_dvd_mul hx (by simpa using dvd_geom_sum₂_self hx)
  have hl : (↑(m * q : ℕ) : ℤ) ∣ (m : ℤ) * m := by
    exact_mod_cast Nat.mul_dvd_mul_left m hd
  have hu := hl.trans hs
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hu
  push_cast at hu
  rw [← pow_mul, he.neg_pow, sub_eq_zero] at hu
  have hp := hq.pos
  have hf : m * q + 1 = (q - 1) * m + (m + 1) := by
    rw [Nat.sub_mul, one_mul, mul_comm m q]
    have := Nat.mul_le_mul_right m hp
    omega
  rw [mod_iff, mod_iff, hf, pow_add, hu, one_mul]

/-- An exact criterion for any prime multiplier, including a prime already dividing m.
The exponent in the divisibility test on the right is the original one. -/
theorem prime_step_iff {k m q : ℕ} (hs : Solution k m) (hq : q.Prime) :
    Solution k (m * q) ↔ m * q ∣ k^(m + 1) + 1 ∧ orderOf (-(k : ZMod m)) ∣ q - 1 := by
  have h := old_modulus_iff hs hq.pos
  have check (ho : orderOf (-(k : ZMod m)) ∣ q - 1) :
      m * q ∣ k^(m * q + 1) + 1 ↔ m * q ∣ k^(m + 1) + 1 := by
    by_cases hd : q ∣ m
    · exact repeated_prime hq hd ho
    have := Fact.mk hq
    have hc := (hq.coprime_iff_not_dvd.mpr hd).symm
    have merge {x : ℕ} (hm : m ∣ x) : m * q ∣ x ↔ q ∣ x :=
      ⟨fun h => (dvd_mul_left q m).trans h, hc.mul_dvd_of_dvd_of_dvd hm⟩
    rw [merge (h.mpr ho), merge hs.2, mod_iff, mod_iff, pow_succ, pow_succ, pow_mul,
      ZMod.pow_card]
  constructor
  · intro hu
    have ho := h.mp ((dvd_mul_right m q).trans hu.2)
    exact ⟨(check ho).mp hu.2, ho⟩
  · rintro ⟨hd, ho⟩
    exact ⟨Nat.mul_pos hs.1 hq.pos, (check ho).mpr hd⟩

/-- For a new odd prime, both tests simplify. -/
theorem step_iff {k m q : ℕ} (hs : Solution k m) (hq : q.Prime) (ho : Odd q) (hn : ¬ q ∣ m) :
    Solution k (m * q) ↔ q ∣ k^(m + 1) + 1 ∧ orderOf (k : ZMod m) ∣ q - 1 := by
  have hc := (hq.coprime_iff_not_dvd.mpr hn).symm
  have he : Even (q - 1) := by
    have := Nat.odd_iff.mp ho
    rw [Nat.even_iff]
    omega
  rw [prime_step_iff hs hq, orderOf_dvd_iff_pow_eq_one, orderOf_dvd_iff_pow_eq_one,
    he.neg_pow]
  exact and_congr_left' ⟨fun h => (dvd_mul_left q m).trans h, hc.mul_dvd_of_dvd_of_dvd hs.2⟩

private lemma prime_residue {k q n : ℕ} (hq : q.Prime)
    (hr : IsPrimitiveRoot (k : ZMod q) n) (hn : 0 < n) : q ≡ 1 [MOD n] := by
  have := Fact.mk hq
  apply Nat.ModEq.symm
  rw [Nat.modEq_iff_dvd' hq.one_lt.le, hr.eq_orderOf]
  exact ZMod.orderOf_dvd_card_sub_one (hr.ne_zero hn.ne')

/-- A primitive prime always passes the exact extension test. -/
theorem step_of_primitive {k m q : ℕ} (hs : Solution k m) (hq : q.Prime)
    (hr : IsPrimitiveRoot (k : ZMod q) (2 * (m + 1))) :
    2 * (m + 1) < q ∧ q ∣ k^(m + 1) + 1 ∧ Solution k (m * q) := by
  have := Fact.mk hq
  have hp := hq.one_lt
  have hm := hs.1
  have hpos : 0 < 2 * (m + 1) := by omega
  have hdiv := (prime_residue hq hr hpos).symm.dvd'
  have hl := Nat.le_of_dvd (by omega : 0 < q - 1) hdiv
  have hnew : q ∣ k^(m + 1) + 1 := by
    rw [mod_iff]
    exact (hr.pow hpos (mul_comm 2 (m + 1))).eq_neg_one_of_two_right
  have hold : orderOf (k : ZMod m) ∣ 2 * (m + 1) := by
    rw [orderOf_dvd_iff_pow_eq_one, mul_comm, pow_mul, (mod_iff k m _).mp hs.2]
    simp
  have hn := Nat.not_dvd_of_pos_of_lt hm (by omega : m < q)
  exact ⟨by omega, hnew, (step_iff hs hq (hq.odd_of_ne_two (by omega)) hn).mpr
    ⟨hnew, hold.trans hdiv⟩⟩

/-- Every solution, even or odd, admits a prime modulo which k has order 2(m+1). -/
theorem extension {k m : ℕ} (hk : 1 < k) (hs : Solution k m) :
    ∃ q : ℕ, q.Prime ∧ IsPrimitiveRoot (k : ZMod q) (2 * (m + 1)) ∧
      2 * (m + 1) < q ∧ q ∣ k^(m + 1) + 1 ∧ Solution k (m * q) := by
  have hm := hs.1
  have h2 : k = 2 → Even (m + 1) := by
    intro he
    have hodd : ¬ 2 ∣ m := by
      intro hd
      have h := hd.trans hs.2
      rw [he, pow_succ] at h
      omega
    rw [Nat.even_iff]
    omega
  obtain ⟨q, hq, hr⟩ := primitive (by omega : 0 < m + 1) hk h2 (by omega)
  exact ⟨q, hq, hr, step_of_primitive hs hq hr⟩

/-- A chain appends one primitive prime at a time. -/
structure Chain (k m : ℕ) (f : ℕ → ℕ) : Prop where
  start : f 0 = m
  valid : ∀ i, Solution k (f i)
  next : ∀ i, ∃ q : ℕ, q.Prime ∧ IsPrimitiveRoot (k : ZMod q) (2 * (f i + 1)) ∧
    f (i + 1) = f i * q

/-- Chains exist starting from every solution. -/
theorem exists_chain {k m : ℕ} (hk : 1 < k) (hs : Solution k m) :
    ∃ f : ℕ → ℕ, Chain k m f := by
  let S := {n : ℕ // Solution k n}
  have step (a : S) : ∃ b : S, ∃ q : ℕ, q.Prime ∧
      IsPrimitiveRoot (k : ZMod q) (2 * (a.val + 1)) ∧ b.val = a.val * q := by
    obtain ⟨q, hq, hr, _, _, hb⟩ := extension hk a.property
    exact ⟨⟨a.val * q, hb⟩, q, hq, hr, rfl⟩
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice step
  let f (i : ℕ) : S := g^[i] ⟨m, hs⟩
  refine ⟨fun i => (f i).val, rfl, fun i => (f i).property, ?_⟩
  intro i
  have he : f (i + 1) = g (f i) := Function.iterate_succ_apply' _ _ _
  rw [he]
  exact hg (f i)

variable {k m : ℕ} {f : ℕ → ℕ}

theorem Chain.strictMono (h : Chain k m f) : StrictMono f := by
  apply strictMono_nat_of_lt_succ
  intro i
  obtain ⟨q, hq, _, he⟩ := h.next i
  rw [he]
  exact lt_mul_right (h.valid i).1 hq.one_lt

/-- Each new term is congruent to the starting solution modulo 2m(m+1). -/
theorem Chain.congruent (h : Chain k m f) (j : ℕ) :
    f j ≡ m [MOD m * (2 * (m + 1))] := by
  induction j with
  | zero => rw [h.start]
  | succ i ih =>
    obtain ⟨q, hq, hr, he⟩ := h.next i
    have ha : m ∣ f i := (ih.dvd_iff (dvd_mul_right _ _)).mpr dvd_rfl
    have hb : m + 1 ∣ f i + 1 := ((ih.add_right 1).dvd_iff
      ((dvd_mul_left (m + 1) 2).trans (dvd_mul_left _ m))).mpr dvd_rfl
    have hu := (prime_residue hq hr (by omega)).mul_left' (f i)
    rw [mul_one] at hu
    rw [he]
    exact (hu.of_dvd (Nat.mul_dvd_mul ha (Nat.mul_dvd_mul_left 2 hb))).trans ih

/-- After j steps the multiplier is squarefree, coprime to the seed, and has exactly
j prime factors. Every one of them is 1 modulo 2(m+1) for the original seed m. -/
theorem Chain.multiplier (h : Chain k m f) (j : ℕ) :
    ∃ t : ℕ, f j = m * t ∧ m.Coprime t ∧ Squarefree t ∧ t.primeFactors.card = j ∧
      ∀ p ∈ t.primeFactors, p ≡ 1 [MOD 2 * (m + 1)] := by
  induction j with
  | zero => exact ⟨1, by simp [h.start]⟩
  | succ i ih =>
    obtain ⟨t, ht, hc, hs, hj, hpr⟩ := ih
    obtain ⟨q, hq, hr, he⟩ := h.next i
    have hl := (step_of_primitive (h.valid i) hq hr).1
    have hn := Nat.not_dvd_of_pos_of_lt (h.valid i).1 (by omega : f i < q)
    have hcop := (hq.coprime_iff_not_dvd.mpr hn).symm
    rw [ht, Nat.coprime_mul_iff_left] at hcop
    have hnew : q ∉ t.primeFactors := fun hmem =>
      (hq.coprime_iff_not_dvd.mp hcop.2.symm) (Nat.dvd_of_mem_primeFactors hmem)
    have hfac : (t * q).primeFactors = insert q t.primeFactors := by
      rw [hcop.2.primeFactors_mul, hq.primeFactors, Finset.union_singleton]
    refine ⟨t * q, by rw [he, ht, mul_assoc], Nat.coprime_mul_iff_right.mpr ⟨hc, hcop.1⟩,
      Nat.squarefree_mul_iff.mpr ⟨hcop.2, hs, (Nat.prime_iff.mp hq).irreducible.squarefree⟩,
      by rw [hfac, Finset.card_insert_of_notMem hnew, hj], ?_⟩
    rw [hfac]
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hprev
    · have hdiv : m + 1 ∣ f i + 1 := (((h.congruent i).add_right 1).dvd_iff
        ((dvd_mul_left (m + 1) 2).trans (dvd_mul_left _ m))).mpr dvd_rfl
      exact (prime_residue hq hr (by omega)).of_dvd (Nat.mul_dvd_mul_left 2 hdiv)
    · exact hpr p hprev

/-- Each step adds exactly one distinct prime factor and preserves squarefreeness
in both directions. -/
theorem Chain.factors (h : Chain k m f) (j : ℕ) :
    (f j).primeFactors.card = m.primeFactors.card + j ∧
      (Squarefree (f j) ↔ Squarefree m) := by
  obtain ⟨t, ht, hc, hs, hj, _⟩ := h.multiplier j
  rw [ht, hc.primeFactors_mul, Finset.card_union_of_disjoint hc.disjoint_primeFactors, hj,
    Nat.squarefree_mul hc]
  simp [hs]

/-- Every solution admits a coprime squarefree multiplier of any prescribed prime-factor count.
All the prime factors can be taken from one arithmetic progression. -/
theorem squarefree_extensions (hk : 1 < k) (hs : Solution k m) (r : ℕ) :
    ∃ t : ℕ, Solution k (m * t) ∧ m.Coprime t ∧ Squarefree t ∧ t.primeFactors.card = r ∧
      ∀ p ∈ t.primeFactors, p ≡ 1 [MOD 2 * (m + 1)] := by
  obtain ⟨f, h⟩ := exists_chain hk hs
  obtain ⟨t, ht, hc, hsq, hj, hpr⟩ := h.multiplier r
  exact ⟨t, ht ▸ h.valid r, hc, hsq, hj, hpr⟩

/-- Every solution lies in an infinite family of solutions congruent to it modulo
2m(m+1), with the same squarefreeness status. -/
theorem infinite_extensions (hk : 1 < k) (hs : Solution k m) :
    {a : ℕ | Solution k a ∧ m ∣ a ∧ a ≡ m [MOD m * (2 * (m + 1))] ∧
      (Squarefree a ↔ Squarefree m)}.Infinite := by
  obtain ⟨f, h⟩ := exists_chain hk hs
  apply (Set.infinite_range_of_injective h.strictMono.injective).mono
  rintro _ ⟨j, rfl⟩
  exact ⟨h.valid j, ((h.congruent j).dvd_iff (dvd_mul_right _ _)).mpr dvd_rfl,
    h.congruent j, (h.factors j).2⟩

/-- Starting at 1 realizes every possible count of distinct primes by a squarefree
solution congruent to 1 modulo 4. -/
theorem squarefree_by_rank (hk : 1 < k) (r : ℕ) :
    ∃ a : ℕ, Solution k a ∧ Squarefree a ∧ a.primeFactors.card = r ∧ a % 4 = 1 := by
  obtain ⟨f, h⟩ := exists_chain hk (show Solution k 1 from ⟨by decide, one_dvd _⟩)
  exact ⟨f r, h.valid r, (h.factors r).2.mpr squarefree_one, by simpa using (h.factors r).1,
    h.congruent r⟩

/-- The squarefree solutions in the residue class 1 modulo 4 form an infinite set. -/
theorem infinite_squarefree (hk : 1 < k) :
    {a : ℕ | Solution k a ∧ Squarefree a ∧ a % 4 = 1}.Infinite := by
  apply (infinite_extensions hk (show Solution k 1 from ⟨by decide, one_dvd _⟩)).mono
  rintro a ⟨ha, _, he, hs⟩
  exact ⟨ha, hs.mpr squarefree_one, he⟩

/-- Gerasimov's original conjecture in its divisibility formulation. -/
theorem solutions (k : ℕ) (hk : 1 < k) :
    {m : ℕ | 0 < m ∧ m ∣ k^(m + 1) + 1}.Infinite :=
  (infinite_squarefree hk).mono (by intro m h; exact h.1)

end Gerasimov
