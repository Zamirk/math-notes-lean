import Antichains
import Mathlib.Data.Nat.Digits.Defs

-- SPDX-License-Identifier: Apache-2.0
-- Credit: @Zamirk, assisted by OpenAI Codex (GPT-6).

/-!
# Minimum number of incomparable summands for 2^r − 1

Adding a power of two raises binary digit weight by at most one. A summand
adds two powers, so the r one-bits force at least ceil(r/2) summands.
Even lengths pair the lowest bit with the highest, repeatedly. Odd lengths use
a block of four outer summands and a scaled even construction.
-/

namespace SunAntichain

/-- Number of ones in the binary expansion. -/
def weight (n : ℕ) := (Nat.digits 2 n).sum

private lemma split (n : ℕ) : weight n = n%2 + weight (n/2) := by
  by_cases hn : n = 0
  · simp [hn, weight]
  exact congrArg List.sum (Nat.digits_of_two_le_of_pos (le_refl 2) (Nat.pos_of_ne_zero hn))
    |>.trans (List.sum_cons ..)

private lemma plus_one (n : ℕ) : weight (n+1) ≤ weight n + 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [split, split n]
    by_cases h : n%2 = 0
    · rw [show (n+1)/2=n/2 by omega]
      omega
    · rw [show (n+1)/2=n/2+1 by omega]
      have := ih (n/2) (by omega)
      omega

/-- Adding one binary place can create at most one additional one-bit. -/
theorem add_bit (n k : ℕ) : weight (n + 2^k) ≤ weight n + 1 := by
  induction k generalizing n with
  | zero => exact plus_one n
  | succ k ih =>
    rw [pow_succ, split, split n, show (n+2^k*2)/2=n/2+2^k by omega]
    have := ih (n/2)
    omega

/-- This lower bound does not require the antichain condition. -/
theorem weight_bound (s : Finset ℕ) (shape : ∀ x ∈ s, Allowed x) :
    weight (∑ x ∈ s, x) ≤ 2*s.card := by
  induction s using Finset.induction_on with
  | empty => simp [weight]
  | @insert a s h ih =>
    have prev := ih fun x hx => shape x (Finset.mem_insert_of_mem hx)
    rw [Finset.sum_insert h, Finset.card_insert_of_notMem h]
    obtain ⟨i, j, rfl⟩ := shape a (Finset.mem_insert_self _ _)
    rw [show (4:ℕ)^j=2^(2*j) by rw [pow_mul]; rfl, add_comm, ← add_assoc]
    have := add_bit (∑ x ∈ s, x) i
    have := add_bit ((∑ x ∈ s, x)+2^i) (2*j)
    omega

theorem weight_mersenne (r : ℕ) : weight (2^r - 1) = r := by
  induction r with
  | zero => simp [weight]
  | succ r ih =>
    have := Nat.one_le_pow r 2 (by decide)
    rw [pow_succ, split, show (2^r*2-1)/2=2^r-1 by omega, ih]
    omega

theorem mersenne_lower {r : ℕ} {s : Finset ℕ} (h : Valid (2^r-1) s) :
    (r+1)/2 ≤ s.card := by
  obtain ⟨shape, total, _⟩ := h
  have b := weight_bound s shape
  rw [total, weight_mersenne] at b
  omega

/-- A sum of one binary power with odd exponent and one with even exponent.
Doubling a balanced summand swaps these roles. -/
private def Balanced (x : ℕ) : Prop := ∃ i j : ℕ, x = 2*4^i + 4^j

private lemma allowed {x} (hx : Balanced x) : Allowed x := by
  obtain ⟨i,j,rfl⟩ := hx
  exact ⟨2*i+1,j,by rw [pow_succ, pow_mul]; ring⟩

private lemma double {x} (hx : Balanced x) : Balanced (2*x) := by
  obtain ⟨i,j,rfl⟩ := hx
  exact ⟨j,i+1,by rw [pow_succ]; ring⟩

/-- Pair the lowest bit with the highest, and double the inner pattern. -/
private lemma paired (k : ℕ) :
    ∃ s : Finset ℕ, (∀ x ∈ s, Balanced x) ∧ (∑ x ∈ s, x) = 4^k-1 ∧
      Incomparable s ∧ s.card = k := by
  induction k with
  | zero => exact ⟨∅, by simp [Incomparable]⟩
  | succ k ih =>
    obtain ⟨s, shape, total, anti, card⟩ := ih
    let x := 2*4^k+1
    let f (i : ℕ) := 2*i
    have fi : Function.Injective f := fun _ _ h => Nat.mul_left_cancel (by decide : 0 < 2) h
    have small (i) (hi : i ∈ s) : 0 < f i ∧ f i < x := by
      have lim : i ≤ 4^k-1 := total ▸ Finset.single_le_sum (f:=id) (fun _ _ => Nat.zero_le _) hi
      have pos : 0 < i := by obtain ⟨a,b,rfl⟩ := shape i hi; positivity
      dsimp [x,f]
      omega
    have fresh : x ∉ s.image f := by
      intro hx
      obtain ⟨i,hi,eq⟩ := Finset.mem_image.mp hx
      exact (small i hi).2.ne eq
    refine ⟨insert x (s.image f), ?_, ?_, ?_, ?_⟩
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl|h
      · exact ⟨k,0,rfl⟩
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
      exact double (shape i hi)
    · rw [Finset.sum_insert fresh, Finset.sum_image fi.injOn, pow_succ]
      dsimp [f,x]
      rw [← Finset.mul_sum,total]
      have := Nat.one_le_pow k 4 (by decide)
      omega
    · intro a ha b hb hd
      rcases Finset.mem_insert.mp ha with rfl|ha <;> rcases Finset.mem_insert.mp hb with rfl|hb
      · rfl
      · obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
        exact ((small j hj).2.not_ge (Nat.le_of_dvd (small j hj).1 hd)).elim
      · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
        have := dvd_trans (dvd_mul_right 2 i) hd
        dsimp [x] at this
        omega
      · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
        exact congrArg f (anti i hi j hj (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) hd))
    · rw [Finset.card_insert_of_notMem fresh, Finset.card_image_of_injective _ fi, card]

/-- Every length 2k has an optimal k-term representation, including k = 0. -/
theorem even_mersenne (k : ℕ) : ∃ s, Valid (2^(2*k)-1) s ∧ s.card = k := by
  obtain ⟨s, shape, total, anti, card⟩ := paired k
  rw [pow_mul]
  exact ⟨s, ⟨fun x hx => allowed (shape x hx), total, anti⟩, card⟩

/-- Four extra summands replace the three highest and four lowest bits.
The middle one of the three high powers splits into two copies of the next. -/
private def outer (u : ℕ) : Finset ℕ := {4*u+1, u+2, u+4, u+8}

private lemma outer_info {u : ℕ} (hd : 16 ∣ u)
    {x : ℕ} (hx : x ∈ outer u) :
    u < x ∧ ¬16 ∣ x ∧ (x = 4*u+1 ∨ (x ≤ u+8 ∧ 2 ∣ x)) := by
  simp [outer] at hx
  omega

private lemma outer_anti {u : ℕ} (hu : 16 ≤ u) (hd : 16 ∣ u) :
    Incomparable (outer u) := by
  intro x hx y hy d
  obtain ⟨lx, _, ax⟩ := outer_info hd hx
  obtain ⟨ly, _, ay⟩ := outer_info hd hy
  have le := Nat.le_of_dvd (by omega : 0 < y) d
  rcases ax with h|⟨_, even⟩
  · omega
  rcases ay with h|⟨upper, _⟩
  · have := dvd_trans even d
    omega
  obtain ⟨q,rfl⟩ := d
  have ht : q ≤ 1 := by
    by_contra! h
    have := Nat.mul_le_mul_left x h
    omega
  interval_cases q <;> omega

private lemma outer_shape {u k : ℕ} (eq : u = 16*4^k) {x : ℕ} (hx : x ∈ outer u) :
    Allowed x := by
  simp [outer] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact ⟨0,k+3,by rw [pow_add, eq]; ring⟩
  · exact ⟨1,k+2,by rw [pow_add, eq]; ring⟩
  · exact ⟨2,k+2,by rw [pow_add, eq]; ring⟩
  · exact ⟨3,k+2,by rw [pow_add, eq]; ring⟩

private lemma outer_size {u : ℕ} (hu : 16 ≤ u) :
    (∑ x ∈ outer u, x) = 7*u+15 ∧ (outer u).card = 4 := by
  have h : 4*u+1 ∉ ({u+2,u+4,u+8} : Finset ℕ) := by simp; omega
  have h' : u+2 ∉ ({u+4,u+8} : Finset ℕ) := by simp
  have h'' : u+4 ∉ ({u+8} : Finset ℕ) := by simp
  simp only [outer, Finset.sum_insert h, Finset.sum_insert h', Finset.sum_insert h'',
    Finset.card_insert_of_notMem h, Finset.card_insert_of_notMem h',
    Finset.card_insert_of_notMem h'', Finset.sum_singleton, Finset.card_singleton]
  exact ⟨by ring, trivial⟩

/-- Shift the inner block four places. Its total is u − 16, strictly below
each outer term, and none of the outer terms is divisible by 16. -/
private lemma large_odd (k : ℕ) :
    ∃ s, Valid (2^(2*k+7)-1) s ∧ s.card = k+4 := by
  obtain ⟨s, shape, total, anti, card⟩ := paired k
  let u := 16*4^k
  let f (i : ℕ) := 16*i
  have hu : 16 ≤ u := by have := Nat.one_le_pow k 4 (by decide); dsimp [u]; omega
  have hd : 16 ∣ u := dvd_mul_right _ _
  have fi : Function.Injective f := fun _ _ h => Nat.mul_left_cancel (by decide : 0 < 16) h
  have small {y} (hy : y ∈ s.image f) : 0 < y ∧ y < u ∧ 16 ∣ y := by
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hy
    have lim : i ≤ 4^k-1 := total ▸ Finset.single_le_sum (f:=id) (fun _ _ => Nat.zero_le _) hi
    have pos : 0 < i := by obtain ⟨a,b,rfl⟩ := shape i hi; positivity
    dsimp [f,u]
    omega
  have dis : Disjoint (outer u) (s.image f) := Finset.disjoint_left.mpr
    fun _ hx hy => (outer_info hd hx).2.1 (small hy).2.2
  obtain ⟨outside, count⟩ := outer_size hu
  refine ⟨outer u ∪ s.image f, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with h|h
    · exact outer_shape (k:=k) rfl h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨a,b,rfl⟩ := shape i hi
    exact allowed ⟨a+2,b+2,by dsimp [f]; rw [pow_add,pow_add]; ring⟩
  · rw [Finset.sum_union dis, outside, Finset.sum_image fi.injOn]
    dsimp [f,u]
    rw [← Finset.mul_sum,total,pow_add,pow_mul]
    norm_num
    have := Nat.one_le_pow k 4 (by decide)
    omega
  · intro x hx y hy d
    rcases Finset.mem_union.mp hx with ax|bx <;> rcases Finset.mem_union.mp hy with ay|by'
    · exact outer_anti hu hd x ax y ay d
    · have h := (outer_info hd ax).1
      have g := small by'
      have := Nat.le_of_dvd g.1 d
      omega
    · exact ((outer_info hd ay).2.1 (dvd_trans (small bx).2.2 d)).elim
    · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp bx
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp by'
      exact congrArg f (anti i hi j hj (Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 16) d))
  · rw [Finset.card_union_of_disjoint dis, count, Finset.card_image_of_injective _ fi, card]
    omega

/-- Every length 2k + 1 with k ≥ 1 has a representation with k + 1 terms. -/
theorem odd_mersenne (k : ℕ) (hk : 1 ≤ k) :
    ∃ s, Valid (2^(2*k+1)-1) s ∧ s.card = k+1 := by
  by_cases large : 3 ≤ k
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le large
    rw [show 2*(3+j)+1=2*j+7 by omega, show 3+j+1=j+4 by omega]
    exact large_odd j
  interval_cases k
  · refine ⟨{2,5}, ⟨?_, by decide, by decide⟩, by decide⟩
    intro x hx
    simp at hx
    rcases hx with rfl|rfl
    · exact ⟨0,0,rfl⟩
    · exact ⟨2,0,rfl⟩
  · refine ⟨{5,9,17}, ⟨?_, by decide, by decide⟩, by decide⟩
    intro x hx
    simp at hx
    rcases hx with rfl|rfl|rfl
    · exact ⟨2,0,rfl⟩
    · exact ⟨3,0,rfl⟩
    · exact ⟨4,0,rfl⟩

/-- The minimum is the binary digit lower bound for every length r ≥ 2. -/
theorem mersenne_optimal (r : ℕ) (hr : 2 ≤ r) :
    IsLeast {k : ℕ | ∃ s, Valid (2^r-1) s ∧ s.card = k} ((r+1)/2) := by
  constructor
  · rcases Nat.even_or_odd r with ⟨k, rfl⟩|⟨k, rfl⟩
    · rw [show k+k=2*k by omega, show (2*k+1)/2=k by omega]
      exact even_mersenne k
    · rw [show (2*k+1+1)/2=k+1 by omega]
      exact odd_mersenne k (by omega)
  · rintro k ⟨s, hs, rfl⟩
    exact mersenne_lower hs

end SunAntichain
