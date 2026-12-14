module

public import Height.Task3.Minor
public import Height.Task3.Projection
public import Height.Task3.Scaling
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Column normalization and the design rank estimate. -/
public section
namespace Height.Work3
open Matrix Finset Real Module

variable {n m r : ℕ} {γ : ℝ} {B : Matrix (Fin r) (Fin m) ℤ}

private lemma cross_sq (D : Design n γ B) (A : Matrix (Fin r) (Fin m) ℝ)
    (hs : ∀ i j, B i j = 0 → A i j = 0) {j k : Fin m} (hjk : j ≠ k) :
    (∑ i, A i j * A i k)^2 = ∑ i, (A i j * A i k)^2 := by
  by_cases h : ∃ i, A i j * A i k ≠ 0
  · obtain ⟨i, hi⟩ := h
    have hm (a) (ha : A a j * A a k ≠ 0) :
        a ∈ univ.filter (fun a => B a j ≠ 0 ∧ B a k ≠ 0) :=
      mem_filter.mpr ⟨mem_univ _, fun hj => ha (by rw [hs _ _ hj, zero_mul]),
        fun hk => ha (by rw [hs _ _ hk, mul_zero])⟩
    have hz (a) (_ : a ∈ univ) (hne : a ≠ i) : A a j * A a k = 0 :=
      Classical.byContradiction fun ha => hne (card_le_one_iff.mp (D.pairs j k hjk) (hm a ha) (hm i hi))
    rw [sum_eq_single_of_mem i (mem_univ _) hz,
      sum_eq_single_of_mem i (mem_univ _) (fun a ha hn => by rw [hz a ha hn]; simp)]
  · have hz (i) := not_ne_iff.mp (not_exists.mp h i)
    simp [hz]

private lemma gram (D : Design n γ B) (A : Matrix (Fin r) (Fin m) ℝ)
    (hs : ∀ i j, B i j = 0 → A i j = 0) (hr : ∀ i, ∑ j, (A i j)^2 = 1)
    {t : ℝ} (ht : 0 < t) (hc : ∀ j, t ≤ ∑ i, (A i j)^2) :
    ∃ G : Matrix (Fin m) (Fin m) ℝ, G.rank ≤ A.rank ∧
      (∑ j, ∑ k, ((1 - G) j k)^2) ≤ m * t⁻¹ := by
  let C (j : Fin m) := ∑ i, (A i j)^2
  have cp (j) : 0 < C j := ht.trans_le (hc j)
  let U := A * diagonal fun j => (√(C j))⁻¹
  let G := Uᵀ * U
  have hu (i j) : (U i j)^2 = (A i j)^2 * (C j)⁻¹ := by
    simp only [U, mul_diagonal, mul_pow, inv_pow, sq_sqrt (cp j).le]
  have hcol (j) : ∑ i, (U i j)^2 = 1 := by
    simp only [hu, ← sum_mul]
    exact mul_inv_cancel₀ (cp j).ne'
  have hrow (i) : ∑ k, (U i k)^2 ≤ t⁻¹ := by
    calc
      _ ≤ ∑ k, (A i k)^2 * t⁻¹ := by
        refine sum_le_sum fun k _ => ?_
        rw [hu]
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        simpa only [one_div] using one_div_le_one_div_of_le ht (hc k)
      _ = _ := by rw [← sum_mul, hr, one_mul]
  have hentry (j k) : ((1 - G) j k)^2 ≤ ∑ i, (U i j)^2 * (U i k)^2 := by
    simp only [G, Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.transpose_apply]
    by_cases h : j = k
    · subst k
      have he : ∑ i, U i j * U i j = 1 := by simpa only [sq] using hcol j
      simp only [ite_true, he, sub_self, zero_pow (by decide : 2 ≠ 0)]
      exact sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (sq_nonneg _)
    · rw [ite_eq_right (fun he => (h he).elim), zero_sub, neg_sq, cross_sq D U (fun i k hk => by simp [U, hs _ _ hk]) h]
      simp [mul_pow]
  refine ⟨G, (rank_mul_le_right _ _).trans (rank_mul_le_left _ _), ?_⟩
  calc
    _ ≤ ∑ _j : Fin m, t⁻¹ := by
      refine sum_le_sum fun j _ => ?_
      refine (sum_le_sum (fun k _ => hentry j k)).trans ?_
      rw [sum_comm]
      simp_rw [← mul_sum]
      calc
        _ ≤ ∑ i, (U i j)^2 * t⁻¹ :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hrow i) (sq_nonneg _)
        _ = _ := by rw [← sum_mul, hcol, one_mul]
    _ = _ := by simp

theorem rankBound : RankGoal := by
  intro n m r γ B hg hm hmn D
  have hn := hm.trans_le hmn
  let t := γ * n / 72
  have ht : 0 < t := by unfold t; positivity
  obtain ⟨A, ha, hs, hr, hc⟩ := scaleDesign D (t := t) (by unfold t; ring) ht
  obtain ⟨G, hG, hf⟩ := gram D A hs hr ht hc
  have hker : finrank ℝ (LinearMap.ker G.mulVecLin) ≤ ⌈72 / γ⌉₊ := by
    have hh : (m : ℝ) * t⁻¹ ≤ 72 / γ := by
      calc
        _ ≤ (n : ℝ) * t⁻¹ := mul_le_mul_of_nonneg_right (by exact_mod_cast hmn) (by positivity)
        _ = _ := by unfold t; field_simp
    exact_mod_cast ((nullity_le G).trans (hf.trans hh)).trans (Nat.le_ceil _)
  have hQ := rankReal_le (B.map (fun z => (z : ℚ)))
  have hrank : G.rank ≤ (B.map (fun z => (z : ℚ))).rank := by
    refine (hG.trans ha).trans ?_
    simpa [Matrix.map_map, Function.comp_def] using hQ
  have hdim := G.mulVecLin.finrank_range_add_finrank_ker
  rw [finrank_pi, Fintype.card_fin] at hdim
  exact hdim.symm.le.trans (Nat.add_le_add hrank hker)

end Height.Work3
