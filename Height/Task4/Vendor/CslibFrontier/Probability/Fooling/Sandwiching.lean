-- Adapted for Height.Task4 on Lean 4.36. See integration/Task4/frontier.py.
/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Height.Task4.Vendor.CslibFrontier.Foundations.BooleanAnalysis.Degree
public import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

namespace Cslib.BitString

open Finset
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} {ε : ℝ} {F : (ι → Bool) → ℝ}
/-- A real function `F` is *gap-sandwiched* at degree `k` and error `ε` if some pair
`L, U ∈ lowDegree ℝ ι k` brackets `F` pointwise with total expected gap `𝔼 x, (U x - L x) ≤ ε`. -/
@[expose] def IsGapSandwiched (k : ℕ) (ε : ℝ) (F : (ι → Bool) → ℝ) : Prop :=
  ∃ L ∈ lowDegree ℝ ι k, ∃ U ∈ lowDegree ℝ ι k,
    (∀ x, L x ≤ F x ∧ F x ≤ U x) ∧ 𝔼 x, (U x - L x) ≤ ε

/-- Boolean negation preserves degree-`k` gap sandwiching with identical expected gap. -/
theorem IsGapSandwiched.not_bool {f : (ι → Bool) → Bool}
    (h : IsGapSandwiched k ε (fun x => bitVal ℝ (f x))) :
    IsGapSandwiched k ε (fun x => bitVal ℝ (!f x)) := by
  obtain ⟨L, hL, U, hU, hLU, hexp⟩ := h
  refine ⟨1 - U, one_sub_mem_lowDegree hU, 1 - L, one_sub_mem_lowDegree hL, fun x => ?_, ?_⟩
  · simp only [Pi.sub_apply, Pi.one_apply, bitVal_not]
    exact ⟨by linarith [(hLU x).right], by linarith [(hLU x).left]⟩
  · have hdiff : (fun x => (1 - L) x - (1 - U) x) = fun x => U x - L x := funext fun x => by
      simp only [Pi.sub_apply, Pi.one_apply]
      ring
    rwa [hdiff]

end Cslib.BitString

end
