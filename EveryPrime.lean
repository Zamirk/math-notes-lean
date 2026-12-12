import TwoUp

/-!
# Eventual return of every prime in the squarefree Two-Up sequence

Samir Kahvedzic, assisted by OpenAI Codex (GPT-6). Apache-2.0.
The argument adapts FahadSirafy's prime supply and spacing lemmas for 2 and 3.
Here the threshold depends on the prime. A free prime is forced even without
assuming that it occurred at the previous possible position.
-/

namespace TwoUp

open OMA.S_oeis_a355895

/-- Conservative threshold chosen to use only the analytic prime estimates. -/
def cutoff (p : ℕ) := (200000 + 60000 * p)^2

/-- The finite certificate and the original induction bound the number of factors
of every term, independently of the prime under consideration. -/
theorem shape_all (n : ℕ) (hn : 0 < n) : Shape (a n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ 100000
    · have h := eVerified (rank := rank) greedy895
        (fun _ _ hg hc => eCheck_ok greedy895 rank_ok hg hc) checkAllEvents
      exact (h n hn small).1
    exact (induction_step greedy895 (by omega) (glob_est n (by omega))
      (fun i hi hlt => ih i hlt hi)).1

/-- At scale U the supply uses H = 7U. Both cost bounds hold uniformly
for every p with 60000 p ≤ U. -/
theorem costs {p U C : ℕ} (hU : 0 < U) (hp : 60000*p ≤ U)
    (hc : 76*U^2 ≤ 1000*C) :
    p*(7*U) ≤ C ∧ p*(7*U)*(7*U)*(7*U) < C*C := by
  constructor
  · have h := Nat.mul_le_mul_right U hp
    nlinarith only [h, hc]
  · have h := Nat.mul_le_mul_right (U^3) hp
    have hs := Nat.pow_le_pow_left hc 2
    have hu : 0 < U^4 := pow_pos hU _
    nlinarith only [h, hs, hu]

/-- Force an arbitrary free prime at a large odd position. -/
theorem take_free {p r : ℕ} (hp : p.Prime) (hn : cutoff p ≤ 2*r+1)
    (hf : FreeAt a r p) : p ∣ a (2*r+1) := by
  let n := 2*r+1
  let s := (r-1)/2
  have hn0 : 40000000000 ≤ n := by
    exact le_trans (Nat.pow_le_pow_left (Nat.le_add_right 200000 (60000*p)) 2) hn
  obtain ⟨X,hX⟩ := Nat.surjective_primeCounting n
  have hnX : n ≤ X+1 := by rw [← hX]; exact Nat.count_le Nat.Prime
  let U := Nat.sqrt X + 1
  let C := X/13
  let H := 7*U
  have hx : 44890000 ≤ X := by omega
  obtain ⟨hu,hc,hxu,hcu⟩ := anChoices (U:=U) (C:=C) hx rfl rfl
  have hnu : n ≤ U*U := by omega
  have high : 200000 + 60000*p ≤ U := by
    by_contra! h
    have lt := Nat.mul_self_lt_mul_self h
    have ge : (200000 + 60000*p)^2 ≤ U*U := hn.trans hnu
    rw [sq] at ge
    omega
  obtain ⟨hC,hb⟩ := costs (p:=p) (by omega : 0 < U) (by omega) hcu
  have hcount : Nat.primeCounting C < s := by
    have h := anCountC (by omega : 1000000 < n) hX hx rfl hc
    simpa [n, s] using h
  have hcnt : Nat.primeCounting H < (s-1)/2 := by
    have h := anCountH (by omega : 1000000 < n) hX hx hu hxu rfl hcu (le_refl H)
    simpa [n, s] using h
  have hgap := anLargeGap (by omega : 0 < n) (by omega : 200000 ≤ U) hnu
  have hs : 2*s+1 ≤ r := by dsimp [s,n] at *; omega
  have hs' : r ≤ 2*s+2 := by dsimp [s]; omega
  have hr : 2*r+1 ≤ n := le_rfl
  have hn' : n ≤ 2*r+2 := Nat.le_succ _
  have hr0 : 0 < r := by unfold n at hn0; omega
  have hsh : ∀ i, 0 < i → i < n → Shape (a i) := fun i hi _ => shape_all i hi
  have hbound : ∀ i, 0 < i → i < n → a i ≤ X :=
    fun i hi hj => term_le_of_primeCounting greedy895 hi (le_trans hj.le hX.ge)
  have supplyFor (t : ℕ) (ht : s ≤ t) (ht' : t ≤ r) : Reserve a n t H := by
    intro q hq
    refine supply greedy895 (by omega) (by omega) hbound hxu.le hsh hq ?_ hgap
    intro i hi hi' hprime
    exact prime_term_large greedy895 (by omega) (fun j hj _ => shape_all j hj) (by omega) hprime
  have hres := supplyFor r (by omega) le_rfl
  have unique := unique_small greedy895 (by omega) hs hs' hr hsh hres
    (supplyFor s le_rfl (by omega)) hcount factor_of_shape
  have low : a n ≤ p * H :=
    cheap greedy895 hr0 hr hn' hres hp (fun i hi hj => hf i hi (by omega))
  change p ∣ a n
  by_contra miss
  have big (q : ℕ) (hq : q.Prime) (hqd : q ∣ a n) : C < q * H := by
    have hneq : p ≠ q := fun e => miss (e.symm ▸ hqd)
    exact unique p q hp hq hneq hf
      (fun i hi hj => free_factor greedy895 (by omega) hn' hq hqd i hi (by omega)) hC
  rcases shape_all n (by omega) with one | prime | ⟨x,y,hx',hy',he⟩
  · exact (greedy895.2 n (by omega)).1.2.2.1 1 (by omega) (by omega) (one.trans greedy895.1.symm)
  · exact (prime_term_large greedy895 (by omega) hsh (by omega : Nat.primeCounting C < (n-1)/2)
      prime).not_ge (low.trans hC)
  · have dx : x ∣ a n := he.symm ▸ Nat.dvd_mul_right x y
    have dy : y ∣ a n := he.symm ▸ Nat.dvd_mul_left y x
    have hprod := Nat.mul_le_mul (big x hx' dx).le (big y hy' dy).le
    rw [show x*H*(y*H) = x*y*H*H by ring, ← he] at hprod
    exact hb.not_ge (hprod.trans (Nat.mul_le_mul_right H (Nat.mul_le_mul_right H low)))

end TwoUp

namespace TwoUp

open OMA.S_oeis_a355895

/-- Once a prime occurs sufficiently late, it returns at its earliest possible index. -/
theorem first_return {p r : ℕ} (hp : p.Prime) (hr : 0 < r)
    (hn : cutoff p ≤ 2*r+1) (hd : p ∣ a r) :
    p ∣ a (2*r+1) ∧ ∀ i, r < i → i ≤ 2*r → ¬ p ∣ a i := by
  have free : FreeAt a r p := by
    intro i hi hle hdi
    exact (greedy_spacing greedy895 hp hr hi hd hdi).not_ge hle
  exact ⟨take_free hp hn free, free⟩

/-- There is a p-divisible term in every sufficiently late window (r, 2r+1]. -/
theorem in_window {p r : ℕ} (hp : p.Prime) (hn : cutoff p ≤ 2*r+1) :
    ∃ i, r < i ∧ i ≤ 2*r+1 ∧ p ∣ a i := by
  by_cases free : FreeAt a r p
  · exact ⟨2*r+1, by omega, le_rfl, take_free hp hn free⟩
  · unfold FreeAt at free
    push Not at free
    obtain ⟨i, hi, hle, hdi⟩ := free
    exact ⟨i, hi, by omega, hdi⟩

/-- All sufficiently late indices carrying p are exactly one geometric progression
after adding one. Its first index is bounded explicitly in terms of p. -/
theorem every_prime (p : ℕ) (hp : p.Prime) :
    ∃ b : ℕ, cutoff p / 2 < b ∧ b ≤ cutoff p + 1 ∧
      ∀ n ≥ b, p ∣ a n ↔ ∃ k : ℕ, n + 1 = (b+1) * 2^k := by
  obtain ⟨b,hb,hb',hit⟩ := in_window (r := cutoff p / 2) hp (by omega)
  have hits (k : ℕ) : p ∣ a ((b+1)*2^k-1) := by
    induction k with
    | zero => simpa using hit
    | succ k ih =>
      have lo : b+1 ≤ (b+1)*2^k := Nat.le_mul_of_pos_right _ (by positivity)
      rw [pow_succ, ← Nat.mul_assoc, show (b+1)*2^k*2-1 = 2*((b+1)*2^k-1)+1 by omega]
      exact (first_return hp (by omega) (by omega) ih).1
  refine ⟨b,hb,by omega,?_⟩
  intro n hn
  constructor
  · intro hn'
    obtain ⟨k,le,lt⟩ := dyadic_bound n (b+1) (by omega) (by omega)
    refine ⟨k,?_⟩
    have lo : b+1 ≤ (b+1)*2^k := Nat.le_mul_of_pos_right _ (by positivity)
    by_contra ne
    have := greedy_spacing greedy895 hp (by omega) (by omega) (hits k) hn'
    omega
  · rintro ⟨k,hk⟩
    have e : (b+1)*2^k-1 = n := by omega
    exact e ▸ hits k

end TwoUp

namespace TwoUp

open OMA.S_oeis_a355895

/-- An elementary estimate for the explicit cutoff. -/
theorem cutoff_large (p : ℕ) : 4*p + 16 ≤ cutoff p := by
  unfold cutoff
  nlinarith

/-- A355897 is defined for each prime. In fact there is a composite multiple
of p by index cutoff p + 1. -/
theorem composite_hit (p : ℕ) (hp : p.Prime) :
    ∃ i : ℕ, 1 ≤ i ∧ i ≤ cutoff p + 1 ∧ p ∣ a i ∧ ¬ (a i).Prime := by
  obtain ⟨i,hi,hle,hd⟩ := in_window (r := cutoff p / 2) hp (by omega)
  have := cutoff_large p
  refine ⟨i, by omega, by omega, hd, ?_⟩
  intro prime
  have count : Nat.primeCounting p ≤ p+1 := Nat.count_le Nat.Prime
  have gt := prime_term_large greedy895 (by omega : 3 ≤ i)
    (fun j hj _ => shape_all j hj) (by omega : Nat.primeCounting p < (i-1)/2) prime
  exact gt.ne ((Nat.prime_dvd_prime_iff_eq hp prime).mp hd)

/-- No two different fixed primes can occur together at a position whose next
return is covered by both bounds. Otherwise the same semiprime appears twice. -/
theorem separate {p q i : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hi : 0 < i) (hp' : cutoff p ≤ 2*i+1) (hq' : cutoff q ≤ 2*i+1)
    (dp : p ∣ a i) (dq : q ∣ a i) : p = q := by
  by_contra ne
  have old := factor_of_shape hp hq ne (shape_all i hi) dp dq
  have fresh := factor_of_shape hp hq ne (shape_all (2*i+1) (by omega))
    (first_return hp hi hp' dp).1 (first_return hq hi hq' dq).1
  exact (greedy895.2 (2*i+1) (by omega)).1.2.2.1 i hi (by omega) (fresh.trans old.symm)

/-- Every prime dividing an even-indexed term beyond the cutoff is excluded. -/
theorem odd_indices {p n : ℕ} (hp : p.Prime) (h : cutoff p < n) (hd : p ∣ a n) :
    Odd n := by
  have lower := cutoff_large p
  by_contra notOdd
  obtain ⟨k,hk⟩ := Nat.not_odd_iff_even.mp notOdd
  obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have free : FreeAt a r p := by
    intro i hi hle di
    have := greedy_spacing greedy895 hp (by omega) (by omega) di hd
    omega
  have dp := take_free hp (by omega) free
  have := greedy_spacing greedy895 hp (by omega) (by omega) dp hd
  omega

end TwoUp
