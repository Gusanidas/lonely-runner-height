module

public import LonelyRunner.LogPacking

@[expose] public section

namespace LonelyRunner

open Real Set MeasureTheory

private theorem ramp_integral {u Z : ℝ} (hu : 0 ≤ u) (hZ : u ≤ Z) :
    (∫ y in (0:ℝ)..Z, exp (y/2)*max (u-y) 0) = 4*exp (u/2)-4-2*u := by
  let f (y : ℝ) := exp (y/2)*max (u-y) 0
  have hc : Continuous f := by dsimp [f]; fun_prop
  have hleft : (∫ y in (0:ℝ)..u, f y) = ∫ y in (0:ℝ)..u, exp (y/2)*(u-y) := by
    apply intervalIntegral.integral_congr; intro y hy
    rw [Set.uIcc_of_le hu] at hy; simp [f,max_eq_left (sub_nonneg.mpr hy.2)]
  have hright : (∫ y in u..Z, f y)=0 := by
    have H : (∫ y in u..Z, f y) = (∫ _ in u..Z, (0:ℝ)) := by
      apply intervalIntegral.integral_congr; intro y hy
      rw [Set.uIcc_of_le hZ] at hy; simp [f,max_eq_right (sub_nonpos.mpr hy.1)]
    rw [H]; simp
  change (∫ y in (0:ℝ)..Z,f y)=_
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _),hleft,hright,add_zero]
  let F (y : ℝ) := (2*(u-y)+4)*exp (y/2)
  have hd (y : ℝ) : HasDerivAt F (exp (y/2)*(u-y)) y := by
    have H := (((((hasDerivAt_const y u).sub (hasDerivAt_id y)).const_mul 2).add_const 4).mul
      (((hasDerivAt_id y).div_const 2).exp))
    convert H using 1
    · rfl
    · dsimp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  dsimp [F]; simp; ring

private theorem tail_integral {Z r : ℝ} (hr : 0 ≤ r) (hZ : 0 ≤ Z) :
    (∫ y in (0:ℝ)..Z, exp (-y/2)*(2+r+y)) ≤ 2*(4+r) := by
  let F (y : ℝ) := -(2*(4+r+y))*exp (-y/2)
  have hd (y : ℝ) : HasDerivAt F (exp (-y/2)*(2+r+y)) y := by
    have H := (((((hasDerivAt_const y (4+r)).add (hasDerivAt_id y)).const_mul 2).neg).mul
      ((((hasDerivAt_id y).neg).div_const 2).exp))
    convert H using 1
    · rfl
    · dsimp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hd y) (Continuous.intervalIntegrable (by fun_prop) _ _)]
  dsimp [F]; simp
  nlinarith only [mul_nonneg (by linarith : 0 ≤ 2*(4+r+Z)) (exp_pos (-Z/2)).le]

/-- The logarithmic term of the weighted product-budget bound for separated neighbors. -/
theorem hyperbola_log_weight {ι : Type*} (T : Finset ι) (f g : ι → ℝ) {b X Y L : ℝ} (hb : 0 ≤ b)
    (hX : 0 < X) (hY : 0 < Y) (hL : 0 < L) (hxy : exp 2*L ≤ X*Y)
    (hf : ∀ i ∈ T,0 < f i ∧ f i ≤ X) (hg : ∀ i ∈ T,0 < g i ∧ g i ≤ Y)
    (hprod : ∀ i ∈ T,f i*g i ≤ L)
    (hbox : ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
      ((T.filter (fun i => f i ≤ A ∧ g i ≤ B)).card:ℝ) ≤ b*A*B) :
    (∑ i ∈ T,1/Real.sqrt (f i*g i)) ≤
      b*Real.sqrt L*(2+(1+exp 2)/2*log (X*Y/L)) := by
  classical
  let r := log (X*Y/L)
  let u (i : ι) := log L-log (g i)-log (f i)
  have hLxy := (show L ≤ exp 2*L by
    simpa using mul_le_mul_of_nonneg_right (Real.one_le_exp (by norm_num : (0:ℝ) ≤ 2)) hL.le).trans hxy
  have hr : 0 ≤ r := Real.log_nonneg ((one_le_div hL).mpr hLxy)
  have hu (i : ι) (hi : i ∈ T) : 0 ≤ u i := by
    have H := Real.log_le_log (mul_pos (hf i hi).1 (hg i hi).1) (hprod i hi)
    rw [Real.log_mul (hf i hi).1.ne' (hg i hi).1.ne'] at H; dsimp [u]; linarith
  let Z := ∑ i ∈ T,u i
  have hZ : 0 ≤ Z := Finset.sum_nonneg hu
  have hle (i : ι) (hi : i ∈ T) : u i ≤ Z := Finset.single_le_sum hu hi
  have hmain := logarithmic_packing T f g hb hX hY (mul_pos (exp_pos 2) hL) hxy hf hg hbox
  have he (i : ι) (hi : i ∈ T) : max (log (exp 2*L)-log (g i)-log (f i)) 0 = 2+u i := by
    rw [Real.log_mul (exp_pos 2).ne' hL.ne',Real.log_exp,show 2+log L-log (g i)-log (f i)=2+u i by dsimp [u]; ring]
    exact max_eq_left (by linarith [hu i hi])
  have hlog : log (X*Y/(exp 2*L))=r-2 := by
    dsimp [r]; rw [Real.log_div (mul_pos hX hY).ne' (mul_pos (exp_pos 2) hL).ne',Real.log_mul (exp_pos 2).ne' hL.ne',
      Real.log_exp,Real.log_div (mul_pos hX hY).ne' hL.ne']; ring
  rw [Finset.sum_congr rfl he,hlog] at hmain
  let G (i : ι) (y : ℝ) := exp (y/2)*max (u i-y) 0
  have hcont (i : ι) : Continuous (G i) := by dsimp [G]; fun_prop
  have hpoint (y : ℝ) (hy : y ∈ Icc 0 Z) :
      ∑ i ∈ T,G i y ≤ b*L*(exp (-y/2)*(2+r+y)) := by
    let C := L*exp (-y)
    have hC : 0 < C := mul_pos hL (exp_pos _)
    have hC' : C ≤ X*Y := (mul_le_of_le_one_right hL.le (Real.exp_le_one_iff.mpr (by linarith only [hy.1]))).trans hLxy
    have H := logarithmic_packing T f g hb hX hY hC hC' hf hg hbox
    have HC : log C=log L-y := by dsimp [C]; rw [Real.log_mul hL.ne' (exp_pos _).ne',Real.log_exp]; ring
    have HC' : log (X*Y/C)=r+y := by dsimp [r]; rw [Real.log_div (mul_pos hX hY).ne' hC.ne',HC,Real.log_div (mul_pos hX hY).ne' hL.ne']; ring
    rw [HC,HC'] at H
    have HE : exp (y/2)*exp (-y)=exp (-y/2) := by rw [← Real.exp_add]; congr 1; ring
    calc
      _ = exp (y/2)*∑ i ∈ T,max (log L-y-log (g i)-log (f i)) 0 := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; dsimp [G,u]; congr 2; ring
      _ ≤ exp (y/2)*(b*C*(2+(r+y))) := mul_le_mul_of_nonneg_left H (exp_pos _).le
      _ = _ := by dsimp [C]; rw [← HE]; ring
  have hcs : Continuous (fun y => ∑ i ∈ T,G i y) := continuous_finsetSum _ (fun i _ => hcont i)
  have hct : Continuous (fun y : ℝ => b*L*(exp (-y/2)*(2+r+y))) := by fun_prop
  have HI := intervalIntegral.integral_mono_on (μ := volume) hZ (hcs.intervalIntegrable _ _) (hct.intervalIntegrable _ _) hpoint
  rw [intervalIntegral.integral_finsetSum (fun i _ => (hcont i).intervalIntegrable _ _),intervalIntegral.integral_const_mul,
    Finset.sum_congr rfl (fun i hi => ramp_integral (hu i hi) (hle i hi))] at HI
  have Htail := HI.trans (mul_le_mul_of_nonneg_left (tail_integral hr hZ) (mul_nonneg hb hL.le))
  have hs (i : ι) : 4*exp (u i/2) = 2*(2+u i)+(4*exp (u i/2)-4-2*u i) := by ring
  have Hsum := Finset.sum_congr (s₁ := T) rfl (fun i _ => hs i)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum] at Hsum
  rw [Finset.sum_add_distrib] at hmain
  have Hfin : (∑ i ∈ T,exp (u i/2)) ≤ b*L*(2+(1+exp 2)/2*r) := by
    nlinarith only [Hsum,hmain,Htail]
  have hid (i : ι) (hi : i ∈ T) : exp (u i/2) = Real.sqrt L*(1/Real.sqrt (f i*g i)) := by
    have HH : u i=log (L/(f i*g i)) := by dsimp [u]; rw [Real.log_div hL.ne' (mul_pos (hf _ hi).1 (hg _ hi).1).ne',
      Real.log_mul (hf _ hi).1.ne' (hg _ hi).1.ne']; ring
    rw [HH,Real.exp_half,Real.exp_log (div_pos hL (mul_pos (hf _ hi).1 (hg _ hi).1)),Real.sqrt_div hL.le]; ring
  rw [Finset.sum_congr rfl hid,← Finset.mul_sum] at Hfin
  apply (le_of_mul_le_mul_left (a := Real.sqrt L) _ (Real.sqrt_pos.mpr hL))
  apply Hfin.trans_eq
  change b*L*(2+(1+exp 2)/2*r) = Real.sqrt L*(b*Real.sqrt L*(2+(1+exp 2)/2*r))
  linear_combination -(b*(2+(1+exp 2)/2*r))*(Real.sq_sqrt hL.le)

end LonelyRunner
