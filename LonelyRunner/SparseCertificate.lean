module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

@[expose] public section

open Real

namespace LonelyRunner

noncomputable def sawtoothVariance (y : ℝ) : ℝ := Int.fract y * (1 - Int.fract y)

/-- A single quadratic inequality on the second unit interval takes the place of
the grid of 8192 cells. The first interval is controlled at its left endpoint. -/
private theorem far_cap {x w L c F y₀ : ℝ}
    (hx : 0 < x) (hF : 0 < F) (hy₀ : 1/2 ≤ y₀)
    (hfirst : x*(y₀*(1-y₀)+c) ≤ F*64*y₀)
    (hlate : x*(1/4+c) ≤ F*64*2)
    (hquad : ∀ y : ℝ, x*((y-1)*(2-y)+c) ≤ F*y*(2*y/(w*x)-L))
    {y : ℝ} (hy : y₀ ≤ y) :
    x*(sawtoothVariance y+c)/(y*max 64 (2*y/(w*x)-L)) ≤ F := by
  have hyp : 0 < y := by linarith
  have hm := le_max_left (64:ℝ) (2*y/(w*x)-L)
  have hscale : 0 ≤ F*y := mul_nonneg hF.le hyp.le
  apply (div_le_iff₀ (mul_pos hyp (lt_of_lt_of_le (by norm_num) hm))).mpr
  rw [← mul_assoc]
  by_cases he : y < 1
  · rw [sawtoothVariance, Int.fract_eq_self.mpr ⟨hyp.le,he⟩]
    have hdecr : y*(1-y) ≤ y₀*(1-y₀) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hy) (show 0 ≤ y+y₀-1 by linarith)]
    nlinarith [mul_le_mul_of_nonneg_left hdecr hx.le,
      mul_le_mul_of_nonneg_left hy hF.le, mul_le_mul_of_nonneg_left hm hscale]
  · by_cases hm2 : y < 2
    · have hfract : Int.fract y = y-1 := by
        rw [← Int.fract_sub_one]; exact Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
      rw [sawtoothVariance, hfract, show 1 - (y-1) = 2-y by ring]
      exact (hquad y).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hscale)
    · have hvar : sawtoothVariance y ≤ 1/4 := by
        dsimp [sawtoothVariance]; nlinarith [sq_nonneg (Int.fract y-1/2)]
      nlinarith [mul_le_mul_of_nonneg_left (show 2 ≤ y by linarith) hF.le,
        mul_le_mul_of_nonneg_left hvar hx.le, mul_le_mul_of_nonneg_left hm hscale]

/-- The uniform-law far-pair cap at the baseline radius, with the original parameters. -/
theorem uniform_far_cap {y : ℝ} (hy : (13/500:ℝ)*(64-2)/2 ≤ y) :
    (sawtoothVariance y + (13/500)*(1+1/(37/25-263/200))/4) /
      (y * max 64 (2*y/(13/500)-2)) ≤ 32089/8184000 := by
  convert far_cap (x := 1) (w := 13/500) (L := 2) (F := 32089/8184000)
    (c := (13/500)*(1+1/(37/25-263/200))/4) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (fun y => ?_) hy using 1
  · simp
  · norm_num
    nlinarith [sq_nonneg (y-(160005157:ℝ)/138481000)]

/-- The conditional Pareto law's far-pair cap at the enlarged radius. -/
theorem pareto_far_cap {y : ℝ} (hy : (1/40:ℝ)*(64-5/2)*(119018/100000)/2 ≤ y) :
    (119018/100000)*(sawtoothVariance y + (1/40)*(2+(247/200)/((247/200-23/20)*(23/20)^2))/4) /
      (y * max 64 (2*y/((1/40)*(119018/100000))-5/2)) ≤ 91501422824400143/28317158400000000000 := by
  apply far_cap (w := 1/40) (L := 5/2) (y₀ := (1/40)*(64-5/2)*(119018/100000)/2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) _ hy
  intro y
  norm_num
  nlinarith [sq_nonneg (y-(2412168758073326757709787:ℝ)/1897286952973060144000000)]

private theorem uniform_log_upper : log ((296:ℝ)/263) < 118205422147 / 10^12 := by
  have h := (abs_le.mp (sum_range_sub_log_div_le (x := (33:ℝ)/559) (by norm_num) 6)).2
  norm_num [Finset.sum_range_succ] at h
  linarith

private theorem pareto_log_lower : 139761942375 / 10^12 < log ((23:ℝ)/20) := by
  have h := sum_range_le_log_div (x := (3:ℝ)/43) (by norm_num) (by norm_num) 6
  norm_num [Finset.sum_range_succ] at h
  linarith

private theorem pareto_log_upper : log ((247:ℝ)/200) < 211070970081 / 10^12 := by
  have h := (abs_le.mp (sum_range_sub_log_div_le (x := (47:ℝ)/447) (by norm_num) 7)).2
  norm_num [Finset.sum_range_succ] at h
  linarith

/-- The right-hand side of the sparse averaging inequality in R3, section 7. -/
noncomputable def sparseLower (gain mean cap w x far : ℝ) : ℝ :=
  (gain-(mean+cap/32)*(1+w+w^2/3)*x^2-31/32*far)/2

theorem uniform_certificate :
    let a : ℝ := 263/200
    let b : ℝ := 37/25
    let m := (a+b)/2-1
    63030107/10^9 < sparseLower (2*(1-log (b/a)/(b-a))) m (a-m) (13/500) 1 (32089/8184000) := by
  dsimp [sparseLower]
  norm_num
  linarith only [uniform_log_upper]

theorem pareto_certificate :
    let a : ℝ := 23/20
    let b : ℝ := 247/200
    let m := (b*log b-a*log a)/(b-a)-1
    2187/10^9 < sparseLower (1-1/(a*b)) m (1-m) (1/40) (119018/100000)
      (91501422824400143/28317158400000000000) := by
  dsimp [sparseLower]
  norm_num
  linarith only [pareto_log_upper, pareto_log_lower]

end LonelyRunner
