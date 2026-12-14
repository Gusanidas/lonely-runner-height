module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace LonelyRunner

private theorem power_tangent {x y r : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    y^r ≤ x^r + r*x^(r-1)*(y-x) := by
  have H := Real.geom_mean_le_arith_mean2_weighted hr (sub_nonneg.mpr hr1) (div_nonneg hy hx.le) zero_le_one
    (by ring : r+(1-r)=1)
  rw [Real.one_rpow,mul_one,Real.div_rpow hy hx.le] at H
  have J := (div_le_iff₀ (Real.rpow_pos_of_pos hx r)).mp H
  rw [Real.rpow_sub_one hx.ne']; calc
    _ ≤ _ := J
    _ = _ := by field_simp [hx.ne']; ring

/-- Balancing the two missing vertex masses can only increase the sum of the four cell bounds. -/
theorem balanced_cell_sum {a b h u : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hu : 0 ≤ u) (hua : u ≤ a^2) (hub : u ≤ b^2) (hh : 0 ≤ h) (hh1 : h ≤ 1) :
    (a^2-u)^(7/10:ℝ)+2*h*(a*b+u)^(7/10:ℝ)+(b^2-u)^(7/10:ℝ) ≤
      (a^2)^(7/10:ℝ)+2*h*(a*b)^(7/10:ℝ)+(b^2)^(7/10:ℝ) := by
  rcases ha.eq_or_lt with ha | ha
  · have hu' : u=0 := by nlinarith
    simp [hu']
  rcases hb.eq_or_lt with hb | hb
  · have hu' : u=0 := by nlinarith
    simp [hu']
  have A := power_tangent (sq_pos_of_pos ha) (sub_nonneg.mpr hua) (by norm_num : (0:ℝ) ≤ 7/10) (by norm_num)
  have B := power_tangent (sq_pos_of_pos hb) (sub_nonneg.mpr hub) (by norm_num : (0:ℝ) ≤ 7/10) (by norm_num)
  have C := power_tangent (mul_pos ha hb) (add_nonneg (mul_nonneg ha.le hb.le) hu) (by norm_num : (0:ℝ) ≤ 7/10) (by norm_num)
  let q : ℝ := 7/10-1
  have hsq (x : ℝ) (hx : 0 < x) : (x^2)^q = (x^q)^2 := by
    rw [← Real.rpow_mul_natCast hx.le,← Real.rpow_natCast_mul hx.le,mul_comm]
  have hbal : 2*h*(a*b)^q ≤ (a^2)^q+(b^2)^q := by
    rw [hsq a ha,hsq b hb,Real.mul_rpow ha.le hb.le]
    have H := mul_le_mul_of_nonneg_right hh1 (mul_nonneg (Real.rpow_nonneg ha.le q) (Real.rpow_nonneg hb.le q))
    nlinarith only [H,sq_nonneg (a^q-b^q)]
  have Hz := mul_le_mul_of_nonneg_right hbal hu
  dsimp [q] at Hz
  nlinarith only [A,B,mul_le_mul_of_nonneg_left C (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hh),Hz]

/-- From the four-cell bound one obtains a new upper bound on the mean missing mass. -/
theorem concentration_iteration {t h T : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (hT : t ≤ T) (hh : 0 ≤ h)
    (hden : 0 < 14/10-(4/10)*T-T^(4/10:ℝ))
    (hcell : 1 ≤ (1-t)^(14/10:ℝ)+2*h*(t*(1-t))^(7/10:ℝ)+t^(14/10:ℝ)) :
    t ≤ (2*h/(14/10-(4/10)*T-T^(4/10:ℝ)))^(10/3:ℝ) := by
  have ha := sub_nonneg.mpr ht1
  have H := power_tangent (x := 1) zero_lt_one ha (by norm_num : (0:ℝ) ≤ 4/10) (by norm_num)
  simp only [Real.one_rpow,mul_one] at H
  have hpow (x : ℝ) (hx : 0 ≤ x) : x^(14/10:ℝ) = x^(4/10:ℝ)*x := by
    rw [show (14/10:ℝ)=4/10+1 by norm_num,Real.rpow_add_one' hx (by norm_num)]
  rw [hpow _ ha,hpow _ ht] at hcell
  have hmid : (t*(1-t))^(7/10:ℝ) ≤ t^(7/10:ℝ) :=
    Real.rpow_le_rpow (mul_nonneg ht ha) (by nlinarith [sq_nonneg t]) (by norm_num)
  have hp := Real.rpow_le_rpow ht hT (by norm_num : (0:ℝ) ≤ 4/10)
  let D := 14/10-(4/10)*T-T^(4/10:ℝ)
  have HD : D*t ≤ 2*h*t^(7/10:ℝ) := by
    dsimp [D]
    nlinarith only [hcell,mul_le_mul_of_nonneg_right H ha,mul_le_mul_of_nonneg_left hmid (by positivity : 0 ≤ 2*h),
      mul_le_mul_of_nonneg_right hp ht,mul_le_mul_of_nonneg_right hT ht]
  rcases ht.eq_or_lt with hzero | ht
  · rw [← hzero]; exact Real.rpow_nonneg (by positivity) _
  have split : t^(3/10:ℝ)*t^(7/10:ℝ)=t := by rw [← Real.rpow_add ht]; norm_num
  have H1 : t^(3/10:ℝ) ≤ 2*h/D := by
    apply (le_div_iff₀ hden).mpr
    apply (le_of_mul_le_mul_right (a := t^(7/10:ℝ)) _ (Real.rpow_pos_of_pos ht _))
    calc
      _ = D*(t^(3/10:ℝ)*t^(7/10:ℝ)) := by ring
      _ ≤ _ := by rw [split]; exact HD
  have HH := Real.rpow_le_rpow (Real.rpow_nonneg ht.le _) H1 (by norm_num : (0:ℝ) ≤ 10/3)
  rw [← Real.rpow_mul ht.le,show (3/10:ℝ)*(10/3)=1 by norm_num,Real.rpow_one] at HH
  exact HH

end LonelyRunner
