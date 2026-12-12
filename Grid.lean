import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Pairwise.Basic

-- SPDX-License-Identifier: Apache-2.0
-- Credit: @Zamirk, assisted by OpenAI Codex (GPT-6).
-- Sharpness of the uniform rank factor at k = 1. Each row and each
-- column of a d by d board has b indexed copies. A row and a column
-- always meet, so a rainbow matching contains at most one edge.

namespace RainbowCover
open Finset

abbrev Cell (d : ℕ) := Fin d × Fin d
abbrev GridEdge (d b : ℕ) := Bool × Fin d × Fin b

variable {d b : ℕ}

def grid (i : GridEdge d b) : Finset (Cell d) :=
  if i.1 then univ ×ˢ {i.2.1} else {i.2.1} ×ˢ univ

noncomputable def paint (i : GridEdge d b) : ℝ :=
  if i.1 then 1 else 0

theorem grid_card (i : GridEdge d b) : (grid i).card = d := by
  unfold grid
  split <;> simp

theorem grid_rainbow (P : Finset (GridEdge d b))
    (hP : (P : Set (GridEdge d b)).Pairwise (fun i j => Disjoint (grid i) (grid j)))
    (hr : (P : Set (GridEdge d b)).InjOn paint) : P.card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  apply hr hi hj
  by_contra hcolor
  have hdis := hP hi hj (fun h => hcolor (congrArg paint h))
  apply not_disjoint_iff.mpr _ hdis
  rcases i with ⟨c, x, u⟩
  rcases j with ⟨f, y, v⟩
  cases c <;> cases f
  · exact (hcolor rfl).elim
  · exact ⟨(x, y), by simp [grid], by simp [grid]⟩
  · exact ⟨(y, x), by simp [grid], by simp [grid]⟩
  · exact (hcolor rfl).elim

-- Whatever single color is removed, take every copy in a surviving
-- direction. The load is exactly b at every vertex.
theorem grid_residual (d b : ℕ) (C : Finset ℝ) (hC : C.card ≤ 1) :
    ∃ P : Finset (GridEdge d b), (∀ i ∈ P, paint i ∉ C) ∧
      (∀ v : Cell d, (P.filter (fun i => v ∈ grid i)).card = b) ∧
      P.card = d*b := by
  classical
  obtain ⟨c, hc⟩ : ∃ c : Bool, (if c then (1:ℝ) else 0) ∉ C := by
    by_cases h : (0:ℝ) ∈ C
    · exact ⟨true, fun h' => zero_ne_one (card_le_one.mp hC 0 h 1 h')⟩
    · exact ⟨false, h⟩
  let P : Finset (GridEdge d b) := {c} ×ˢ (univ ×ˢ univ)
  refine ⟨P, ?_, ?_, by simp [P]⟩
  · intro i hi
    have hc' : i.1 = c := mem_singleton.mp (mem_product.mp hi).1
    simpa only [paint, hc'] using hc
  · intro v
    have he : P.filter (fun i => v ∈ grid i) =
        ({c} ×ˢ ({if c then v.2 else v.1} ×ˢ univ)) := by
      rcases v with ⟨x, y⟩
      ext ⟨f, i, j⟩
      cases c <;> cases f <;> simp [P, grid] <;> exact eq_comm
    rw [he]
    simp

-- The case b = 1 gives a genuine matching of size d after any deletion.
theorem grid_matching (d : ℕ) (C : Finset ℝ) (hC : C.card ≤ 1) :
    ∃ P : Finset (GridEdge d 1), (∀ i ∈ P, paint i ∉ C) ∧
      (P : Set (GridEdge d 1)).Pairwise (fun i j => Disjoint (grid i) (grid j)) ∧
      P.card = d := by
  obtain ⟨P, hP, hload, hcard⟩ := grid_residual d 1 C hC
  refine ⟨P, hP, ?_, by simpa using hcard⟩
  intro i hi j hj hne
  apply disjoint_left.mpr
  intro v hvi hvj
  exact hne (card_le_one.mp (hload v).le i (mem_filter.mpr ⟨hi, hvi⟩)
    j (mem_filter.mpr ⟨hj, hvj⟩))

end RainbowCover
