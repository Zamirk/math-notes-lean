import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Find
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Set.Pairwise.Basic

-- SPDX-License-Identifier: Apache-2.0
-- Credit: @Zamirk, assisted by OpenAI Codex (GPT-6).
-- Reduction by @bennybuoy, https://github.com/lefttosolve2/open-math-agents/pull/117663
-- The maximum rainbow matching gives two certificates: a set of colors
-- and a vertex cover for the remaining edges. The edge family may be
-- infinite. Only the sizes of finite rainbow matchings must be bounded.

namespace RainbowCover
open Finset

theorem cover {I V R : Type*} (allowed : I → Prop) (e : I → Finset V)
    (r : I → R) (k d : ℕ) (hd : ∀ i, allowed i → (e i).card ≤ d)
    (hb : ∀ P : Finset I, (∀ i ∈ P, allowed i) →
      (P : Set I).Pairwise (fun i j => Disjoint (e i) (e j)) →
      (P : Set I).InjOn r → P.card ≤ k) :
    ∃ (C : Finset R) (W : Finset V), C.card ≤ k ∧ W.card ≤ d * C.card ∧
      ∀ i, allowed i → r i ∉ C → ∃ v ∈ W, v ∈ e i := by
  classical
  let size := fun n : ℕ => ∃ M : Finset I, M.card = n ∧
    (∀ i ∈ M, allowed i) ∧ (M : Set I).Pairwise (fun i j => Disjoint (e i) (e j)) ∧
    (M : Set I).InjOn r
  have empty : size 0 := ⟨∅, rfl, by simp, by simp, by simp⟩
  obtain ⟨M, hM, ha, hp, hr⟩ :=
    Nat.findGreatest_spec (P := size) (Nat.zero_le k) empty
  refine ⟨M.image r, M.biUnion e, ?_, ?_, ?_⟩
  · rw [card_image_of_injOn hr]
    exact hb M ha hp hr
  · rw [card_image_of_injOn hr, mul_comm]
    exact card_biUnion_le_card_mul M e d (fun i hi => hd i (ha i hi))
  · intro i hi hcolor
    have hnew : i ∉ M := fun h => hcolor (mem_image_of_mem r h)
    by_contra hnone
    have hdis (j : I) (hj : j ∈ M) : Disjoint (e i) (e j) :=
      disjoint_left.mpr fun v hvi hvj => hnone ⟨v, mem_biUnion.mpr ⟨j, hj, hvj⟩, hvi⟩
    have ha' : ∀ j ∈ insert i M, allowed j := by
      intro j hj
      rcases mem_insert.mp hj with rfl | h
      · exact hi
      · exact ha j h
    have hp' : (↑(insert i M) : Set I).Pairwise (fun x y => Disjoint (e x) (e y)) := by
      rw [coe_insert, Set.pairwise_insert]
      exact ⟨hp, fun j hj _ => ⟨hdis j hj, (hdis j hj).symm⟩⟩
    have hr' : Set.InjOn r (↑(insert i M) : Set I) := by
      rw [coe_insert, Set.injOn_insert hnew]
      exact ⟨hr, fun h => hcolor (mem_image.mpr h)⟩
    have bigger := Nat.le_findGreatest (P := size) (hb _ ha' hp' hr')
      ⟨insert i M, rfl, ha', hp', hr'⟩
    rw [card_insert_of_notMem hnew, ← hM] at bigger
    exact (Nat.not_succ_le_self _) bigger

-- A cover of size m bounds a disjoint packing by m. More generally
-- a family in which each cover vertex occurs at most b times has size ≤ mb.
theorem packing {I V : Type*} [DecidableEq V] (P : Finset I) (W : Finset V)
    (e : I → Finset V) (b : ℕ)
    (hit : ∀ i ∈ P, ∃ v ∈ W, v ∈ e i)
    (load : ∀ v ∈ W, (P.filter fun i => v ∈ e i).card ≤ b) :
    P.card ≤ W.card * b := by
  classical
  let F := fun v => P.filter (fun i => v ∈ e i)
  have sub : P ⊆ W.biUnion F := by
    intro i hi
    obtain ⟨v, hv, hvi⟩ := hit i hi
    exact mem_biUnion.mpr ⟨v, hv, mem_filter.mpr ⟨hi, hvi⟩⟩
  exact (card_le_card sub).trans (card_biUnion_le_card_mul W F b load)

/-- A single palette works simultaneously for every capacity and every residual family. -/
theorem thin {I V R : Type*} [DecidableEq V] (allowed : I → Prop) (e : I → Finset V)
    (r : I → R) (k d : ℕ) (hd : ∀ i, allowed i → (e i).card ≤ d)
    (hb : ∀ P : Finset I, (∀ i ∈ P, allowed i) →
      (P : Set I).Pairwise (fun i j => Disjoint (e i) (e j)) →
      (P : Set I).InjOn r → P.card ≤ k) :
    ∃ C : Finset R, C.card ≤ k ∧ ∀ (P : Finset I) (b : ℕ),
      (∀ i ∈ P, allowed i ∧ r i ∉ C) →
      (∀ v, (P.filter fun i => v ∈ e i).card ≤ b) →
      P.card ≤ d * C.card * b := by
  obtain ⟨C, W, hC, hW, hit⟩ := cover allowed e r k d hd hb
  refine ⟨C, hC, ?_⟩
  intro P b ok load
  exact (packing P W e b (fun i hi => hit i (ok i hi).1 (ok i hi).2)
    (fun v _ => load v)).trans (Nat.mul_le_mul_right _ hW)

end RainbowCover

theorem RainbowCover.triples :
    ∀ (I V : Type) [Fintype I] [DecidableEq V] (U : Finset V)
    (e : I → Finset V) (r : I → ℝ) (k : ℕ),
    (∀ i, (e i).card ≤ 3) →
    (∀ P : Finset I, (∀ i ∈ P, e i ⊆ U) →
      (P : Set I).Pairwise (fun i j => Disjoint (e i) (e j)) →
      (P : Set I).InjOn r → P.card ≤ k) →
    ∃ C : Finset ℝ, C.card ≤ k ∧
      ∀ P : Finset I, (∀ i ∈ P, e i ⊆ U ∧ r i ∉ C) →
        (P : Set I).Pairwise (fun i j => Disjoint (e i) (e j)) → P.card ≤ 3 * k := by
  intro I V _ _ U e r k hd hb
  obtain ⟨C, W, hC, hW, hit⟩ :=
    RainbowCover.cover (fun i => e i ⊆ U) e r k 3 (fun i _ => hd i) hb
  refine ⟨C, hC, fun P ha hp => ?_⟩
  have hload : ∀ v ∈ W, (P.filter fun i => v ∈ e i).card ≤ 1 := by
    intro v _
    apply Finset.card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi, hvi⟩ := Finset.mem_filter.mp hi
    obtain ⟨hj, hvj⟩ := Finset.mem_filter.mp hj
    exact by_contra fun h => Finset.disjoint_left.mp (hp hi hj h) hvi hvj
  have h := RainbowCover.packing P W e 1
    (fun i hi => hit i (ha i hi).1 (ha i hi).2) hload
  rw [mul_one] at h
  exact h.trans (hW.trans (Nat.mul_le_mul_left 3 hC))
