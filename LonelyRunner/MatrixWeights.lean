module

public import LonelyRunner.EnvelopeNorm

@[expose] public section

namespace LonelyRunner

private theorem kernel_pos {R : ℝ} (hR : 0 < R) : 0 < boxKernel R := by
  apply lt_min (by positivity)
  have H := Real.log_nonneg ((by norm_num : (1:ℝ) ≤ 37/5).trans (le_max_right R _))
  positivity

theorem separated_weights {a b R : ℝ} (ha : 0 < a) (hb : 0 < b) (hR : 0 < R) :
    let j := b*boxKernel R
    let i := 2*a*(1+min 1 (Real.sqrt (R/1270)))
    let D := separatedNorm R a b
    2*a ≤ D ∧ j ≤ D ∧ ∃ x y : ℝ,0 < x ∧ 0 < y ∧
      i*x+j*y ≤ D*x ∧ (4*a)*x+j*y ≤ D*y := by
  let j := b*boxKernel R
  let i := 2*a*(1+min 1 (Real.sqrt (R/1270)))
  let d := (i+j+Real.sqrt ((i-j)^2+16*a*j))/2
  have hj : 0 < j := mul_pos hb (kernel_pos hR)
  have hs : 0 ≤ min 1 (Real.sqrt (R/1270)) := le_min (by norm_num) (Real.sqrt_nonneg _)
  have hs' := min_le_left (1:ℝ) (Real.sqrt (R/1270))
  have hi : 2*a ≤ i := by dsimp [i]; nlinarith only [mul_nonneg ha.le hs]
  have hi' : i ≤ 4*a := by dsimp [i]; nlinarith only [mul_le_mul_of_nonneg_left hs' ha.le]
  have hd : |i-j| ≤ Real.sqrt ((i-j)^2+16*a*j) := by
    refine (Real.le_sqrt (abs_nonneg _) (by positivity)).mpr ?_
    rw [sq_abs]; nlinarith only [mul_nonneg ha.le hj.le]
  have hdi : i ≤ d := by dsimp [d]; linarith only [(le_abs_self (i-j)).trans hd]
  have hdj : j ≤ d := by dsimp [d]; linarith only [(neg_le_abs (i-j)).trans hd]
  change 2*a ≤ min (4*a+j) d ∧ j ≤ min (4*a+j) d ∧ ∃ x y : ℝ,0 < x ∧ 0 < y ∧ _
  refine ⟨le_min (by linarith) (hi.trans hdi),le_min (by linarith) hdj,?_⟩
  change ∃ x y : ℝ,0 < x ∧ 0 < y ∧ i*x+j*y ≤ min (4*a+j) d*x ∧ (4*a)*x+j*y ≤ min (4*a+j) d*y
  by_cases h : 4*a+j ≤ d
  · rw [min_eq_left h]; exact ⟨1,1,by norm_num,by norm_num,by simpa using add_le_add_left hi' j,by simp⟩
  · rw [min_eq_right (le_of_not_ge h)]
    obtain ⟨hpos,h₁,h₂⟩ := schur_two_type_weights (i := i) ha hj
    exact ⟨d-j,4*a,hpos,by positivity,h₁.le,h₂.le⟩

/-- The factor 31/1000 uniformly pays for rough units in the preliminary bound. -/
theorem norm_pays_units {a b R : ℝ} (ha : (171133064/10^10:ℝ) ≤ a) (hb : 0 < b) (hR : 0 < R) :
    (31/1000)*(1+4*a+b*boxKernel R) ≤ separatedNorm R a b := by
  have ha' := (by norm_num : (0:ℝ) < 171133064/10^10).trans_le ha
  have H := separated_weights ha' hb hR
  change 2*a ≤ separatedNorm R a b ∧ b*boxKernel R ≤ separatedNorm R a b ∧ _ at H
  linarith only [H.1,H.2.1,ha]

end LonelyRunner
