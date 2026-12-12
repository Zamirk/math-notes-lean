import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

-- SPDX-License-Identifier: Apache-2.0
-- Credit: @Zamirk, assisted by OpenAI Codex (GPT-6).
-- Reduction by @bennybuoy, https://github.com/lefttosolve2/open-math-agents/pull/93345
-- Related integer cutoff by @xor2k for the sibling R2.H2, with
-- 1 + log(N/s) and exponent 1/(2B), https://github.com/lefttosolve2/open-math-agents/pull/176951
-- Here we invert the real bound exactly and classify all admissible
-- pairs of constants, including the endpoint exponent 1/B.

namespace ProgressionCutoff
open Filter Real

-- For real sizes the diagonal is crossed precisely at this threshold.
theorem crossing {A B N s : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hN : 1 ≤ N) (hs : 0 < s) (hle : s ≤ N) :
    N < exp (-A * log (2*N/s) ^ B) * N^2 ↔
      exp (-(A ^ B⁻¹)⁻¹ * (log N) ^ B⁻¹) * (2*N) < s := by
  have hn : 0 < N := zero_lt_one.trans_le hN
  have hr : 0 ≤ log (2*N/s) := log_nonneg ((one_le_div hs).mpr (by linarith))
  have hl := log_nonneg hN
  calc
    _ ↔ log (2*N/s) ^ B < log N / A := by
      rw [← log_lt_log_iff hn (mul_pos (exp_pos _) (sq_pos_of_pos hn)),
        log_mul (exp_pos _).ne' (by positivity), log_exp, log_pow, lt_div_iff₀ hA]
      push_cast
      constructor <;> intro h <;> linarith
    _ ↔ log (2*N/s) < (log N / A) ^ B⁻¹ := by
      have h := div_nonneg hl hA.le
      rw [← rpow_lt_rpow_iff hr (rpow_nonneg h _) hB, rpow_inv_rpow h hB.ne']
    _ ↔ _ := by
      rw [div_rpow hl hA.le, log_div (by positivity) hs.ne',
        ← log_lt_log_iff (mul_pos (exp_pos _) (by positivity)) hs,
        log_mul (exp_pos _).ne' (by positivity), log_exp, div_eq_mul_inv]
      constructor <;> intro h <;> linarith

-- Test the implication for every real size at a fixed N. If the
-- proposed cutoff is too low, the smaller of N and the crossing
-- threshold is already a counterexample.
theorem all_sizes {A B c e N : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hc : 0 < c) (hN : 1 < N) :
    (∀ s : ℝ, s ≤ N → exp (-c * (log N)^e) * N < s →
      N < exp (-A * log (2*N/s) ^ B) * N^2) ↔
    log 2 + c*(log N)^e ≤ (A ^ B⁻¹)⁻¹ * (log N)^B⁻¹ := by
  let L := exp (-c * (log N)^e) * N
  let T := exp (-(A ^ B⁻¹)⁻¹ * (log N)^B⁻¹) * (2*N)
  have hn : 0 < N := zero_lt_one.trans hN
  have hL : 0 < L := mul_pos (exp_pos _) hn
  have hT : 0 < T := by unfold T; positivity
  have hsmall : L < N := by
    have := rpow_pos_of_pos (log_pos hN) e
    unfold L
    rw [mul_lt_iff_lt_one_left hn, exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hc) this
  have hcut : T ≤ L ↔ log 2 + c*(log N)^e ≤ (A ^ B⁻¹)⁻¹ * (log N)^B⁻¹ := by
    rw [← log_le_log_iff hT hL]
    unfold L T
    rw [log_mul (exp_pos _).ne' (by positivity), log_exp,
      log_mul (exp_pos _).ne' hn.ne', log_exp, log_mul (by norm_num) hn.ne']
    constructor <;> intro h <;> linarith
  rw [← hcut]
  constructor
  · intro h
    by_contra! hbad
    have hlt : L < min N T := lt_min hsmall hbad
    have herr : T < min N T := (crossing hA hB hN.le (hL.trans hlt)
      (min_le_left N T)).mp (h _ (min_le_left N T) hlt)
    exact (min_le_right N T).not_gt herr
  · intro h s hs hlt
    exact (crossing hA hB hN.le (hL.trans hlt) hs).mpr (h.trans_lt hlt)

lemma large {e K : ℝ} (he : 0 < e) (hK : 0 ≤ K) :
    ∀ᶠ N : ℕ in atTop, K ≤ (log N)^e := by
  have ht : Tendsto (fun N : ℕ => log (N : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (K ^ e⁻¹)] with N hN
  exact (rpow_inv_rpow hK he.ne').ge.trans (rpow_le_rpow (rpow_nonneg hK _) hN he.le)

lemma exponents {a b c e : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (he : 0 < e) :
    (∀ᶠ N : ℕ in atTop, log 2 + c*(log N)^e ≤ a*(log N)^b) ↔
      e < b ∨ e = b ∧ c < a := by
  have h2 : 0 < log 2 := log_pos (by norm_num)
  constructor
  · intro h
    rcases lt_trichotomy e b with hlt | heq | hgt
    · exact Or.inl hlt
    · refine Or.inr ⟨heq, ?_⟩
      subst e
      obtain ⟨N, hN, hpos⟩ := (h.and (eventually_ge_atTop (2:ℕ))).exists
      have hn : (1:ℝ) < N := by exact_mod_cast hpos
      by_contra! hbad
      have hmul := mul_le_mul_of_nonneg_right hbad (rpow_nonneg (log_pos hn).le b)
      linarith
    · obtain ⟨N, hN, hlarge, hpos⟩ := (h.and ((large (sub_pos.mpr hgt)
        (div_pos ha hc).le).and (eventually_ge_atTop (2:ℕ)))).exists
      have hn : (1:ℝ) < N := by exact_mod_cast hpos
      have hl := log_pos hn
      have hmul := mul_le_mul_of_nonneg_right ((div_le_iff₀ hc).mp hlarge) (rpow_nonneg hl.le b)
      have hr : (log N)^(e-b) * (log N)^b = (log N)^e := by
        rw [← rpow_add hl, sub_add_cancel]
      have hbad : a*(log N)^b ≤ c*(log N)^e := by
        rw [← hr]
        exact hmul.trans_eq (by ring)
      linarith
  · rintro (hlt | ⟨rfl, hlt⟩)
    · filter_upwards [large he h2.le, large (sub_pos.mpr hlt)
        (div_pos (add_pos hc zero_lt_one) ha).le,
        eventually_ge_atTop (2:ℕ)] with N hN hlarge hpos
      have hn : (1:ℝ) < N := by exact_mod_cast hpos
      have hl := log_pos hn
      have hmul := mul_le_mul_of_nonneg_right ((div_le_iff₀ ha).mp hlarge) (rpow_nonneg hl.le e)
      calc
        _ ≤ (c+1)*(log N)^e := by linarith
        _ ≤ _ := hmul.trans_eq (by
          rw [mul_right_comm, ← rpow_add hl, sub_add_cancel, mul_comm])
    · filter_upwards [large he (div_pos h2 (sub_pos.mpr hlt)).le] with N hlarge
      have := (div_le_iff₀ (sub_pos.mpr hlt)).mp hlarge
      linarith

theorem admissible {A B c e : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hc : 0 < c) (he : 0 < e) :
    (∀ᶠ N : ℕ in atTop, ∀ s : ℝ, s ≤ N → exp (-c * (log N)^e) * N < s →
      (N : ℝ) < exp (-A * log (2*N/s) ^ B) * (N : ℝ)^2) ↔
    e < B⁻¹ ∨ e = B⁻¹ ∧ c < (A ^ B⁻¹)⁻¹ := by
  rw [← exponents (inv_pos.mpr (rpow_pos_of_pos hA B⁻¹)) (inv_pos.mpr hB) hc he]
  apply Filter.eventually_congr
  filter_upwards [eventually_ge_atTop (2:ℕ)] with N hN
  exact all_sizes hA hB hc (by exact_mod_cast hN)

end ProgressionCutoff

open Filter Real in
theorem ProgressionCutoff.densityThreshold :
    ∀ A B : ℝ, 0 < A → 0 < B → ∃ c e : ℝ, 0 < c ∧ 0 < e ∧
    ∀ᶠ N : ℕ in atTop, ∀ s : ℝ, s ≤ N →
      exp (-c * (log N) ^ e) * N < s →
      (N : ℝ) < exp (-A * (log (2 * N / s)) ^ B) * (N : ℝ) ^ 2 := by
  intro A B hA hB
  have ha := inv_pos.mpr (Real.rpow_pos_of_pos hA B⁻¹)
  have hc := half_pos ha
  have he := inv_pos.mpr hB
  exact ⟨_, _, hc, he, (ProgressionCutoff.admissible hA hB hc he).mpr
    (Or.inr ⟨rfl, half_lt_self ha⟩)⟩
