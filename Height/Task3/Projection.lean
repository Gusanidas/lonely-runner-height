module

public import Height.Design
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.Linarith

/-! A Frobenius bound on nullity via the orthogonal projection onto the kernel. -/
public section
namespace Height.Work3
open Matrix Finset Module

variable {m : ℕ}

private theorem projection (G : Matrix (Fin m) (Fin m) ℝ) :
    ∃ P : Matrix (Fin m) (Fin m) ℝ, Pᵀ = P ∧ P * P = P ∧ G * P = 0 ∧
      P.trace = (finrank ℝ (LinearMap.ker G.mulVecLin) : ℝ) := by
  let V := LinearMap.ker G.mulVecLin
  let b := Module.finBasis ℝ V
  let K : Matrix (Fin m) (Fin (finrank ℝ V)) ℝ := Matrix.of fun i j => (b j).val i
  have hz : G * K = 0 := by
    ext i j
    exact congrFun (LinearMap.mem_ker.mp (b j).property) i
  have hi : LinearIndependent ℝ K.col :=
    b.linearIndependent.map' V.subtype (Submodule.ker_subtype _)
  let D := Kᵀ * K
  have hu : IsUnit D.det := by
    rw [← isUnit_iff_isUnit_det, ← mulVec_surjective_iff_isUnit,
      mulVec_surjective_iff_rank_eq_card, show D = Kᵀ * K from rfl, rank_transpose_mul_self,
      rank_eq_finrank_span_cols, finrank_span_eq_card hi]
  have hs : Dᵀ = D := by simp [D]
  have hl : D⁻¹ * Kᵀ * K = 1 := by
    rw [Matrix.mul_assoc]
    exact D.nonsing_inv_mul hu
  refine ⟨K * (D⁻¹ * Kᵀ), ?_, ?_, ?_, ?_⟩
  · rw [transpose_mul, transpose_mul, transpose_transpose, transpose_nonsing_inv, hs,
      Matrix.mul_assoc]
  · rw [Matrix.mul_assoc K, ← Matrix.mul_assoc (D⁻¹ * Kᵀ), hl, Matrix.one_mul]
  · rw [← Matrix.mul_assoc, hz, Matrix.zero_mul]
  · rw [trace_mul_comm, hl, trace_one, Fintype.card_fin]

theorem nullity_le (G : Matrix (Fin m) (Fin m) ℝ) :
    (finrank ℝ (LinearMap.ker G.mulVecLin) : ℝ) ≤
      ∑ j, ∑ k, ((1 - G) j k)^2 := by
  obtain ⟨P, hs, hi, hz, ht⟩ := projection G
  have hp : (1 - G) * P = P := by rw [sub_mul, hz, one_mul, sub_zero]
  rw [← ht, Matrix.trace]
  refine sum_le_sum fun j _ => ?_
  change P j j ≤ _
  have h : ∑ k, (2 * ((1 - G) j k * P k j) - P j k * P k j) ≤
      ∑ k, ((1 - G) j k)^2 := by
    refine sum_le_sum fun k _ => ?_
    have e : P k j = P j k := congrArg (fun M => M j k) hs
    rw [e]
    nlinarith [sq_nonneg ((1 - G) j k - P j k)]
  rw [sum_sub_distrib, ← mul_sum, ← Matrix.mul_apply, ← Matrix.mul_apply, hp, hi] at h
  linarith

end Height.Work3
