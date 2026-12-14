module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

namespace LonelyRunner

open Real Set MeasureTheory

/-- A linear bound on weighted prefix counts costs a factor of two for inverse square-root weights. -/
theorem weighted_prefix_sqrt {ι : Type*} (T : Finset ι) (f w : ι → ℝ) {b X : ℝ} (hX : 0 < X)
    (hf : ∀ i ∈ T,0 < f i ∧ f i ≤ X)
    (hcount : ∀ A : ℝ, 0 ≤ A → (∑ i ∈ T.filter (fun i => f i ≤ A),w i) ≤ b*A) :
    (∑ i ∈ T,w i/Real.sqrt (f i)) ≤ 2*b*Real.sqrt X := by
  classical
  let k (i : ι) := log X-log (f i)
  have hk (i : ι) (hi : i ∈ T) : 0 ≤ k i := sub_nonneg.mpr (Real.log_le_log (hf _ hi).1 (hf _ hi).2)
  let F (i : ι) (s : ℝ) := (Ioc 0 (k i)).indicator (fun z => w i*exp (z/2)) s
  let G (s : ℝ) := (Ioi (0:ℝ)).indicator (fun z => b*X*exp ((-(1/2):ℝ)*z)) s
  have hint (i : ι) : Integrable (F i) := (integrable_indicator_iff measurableSet_Ioc).mpr
    ((Continuous.integrableOn_Icc (by fun_prop : Continuous (fun z : ℝ => w i*exp (z/2)))).mono_set Ioc_subset_Icc_self)
  have hG : Integrable G := (integrable_indicator_iff measurableSet_Ioi).mpr
    ((integrableOn_exp_mul_Ioi (by norm_num : (-(1/2):ℝ)<0) 0).const_mul (b*X))
  have hmass (i : ι) (hi : i ∈ T) : ∫ s, F i s = 2*w i*(exp (k i/2)-1) := by
    change (∫ s, (Ioc 0 (k i)).indicator (fun z => w i*exp (z/2)) s)=_
    rw [integral_indicator measurableSet_Ioc,integral_const_mul,← intervalIntegral.integral_of_le (hk i hi)]
    have hd (z : ℝ) : HasDerivAt (fun y : ℝ => 2*exp (y/2)) (exp (z/2)) z := by
      convert (((hasDerivAt_id z).div_const 2).exp.const_mul 2) using 1
      · rfl
      · dsimp; ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd z) (Continuous.intervalIntegrable (by fun_prop) _ _)]
    simp; ring
  have H (s : ℝ) : (∑ i ∈ T,F i s) ≤ G s := by
    by_cases h : 0 < s
    · have he (i : ι) (hi : i ∈ T) : s ∈ Ioc 0 (k i) ↔ f i ≤ X*exp (-s) := by
        simp only [Set.mem_Ioc,h,true_and,k]
        rw [show s ≤ log X-log (f i) ↔ log (f i) ≤ log X-s by constructor <;> intro H <;> linarith,
          ← Real.exp_le_exp,Real.exp_log (hf _ hi).1,Real.exp_sub,Real.exp_log hX,Real.exp_neg,div_eq_mul_inv]
      have hsum : (∑ i ∈ T,F i s) = (∑ i ∈ T.filter (fun i => f i ≤ X*exp (-s)),w i)*exp (s/2) := by
        rw [Finset.sum_mul,Finset.sum_filter]; apply Finset.sum_congr rfl
        intro i hi; simp only [F,Set.indicator,he i hi]
      rw [hsum,show G s=b*X*exp ((-(1/2):ℝ)*s) from Set.indicator_of_mem h _]
      apply (mul_le_mul_of_nonneg_right (hcount _ (mul_pos hX (exp_pos _)).le) (exp_pos _).le).trans_eq
      rw [show b*(X*exp (-s))*exp (s/2) = b*X*(exp (-s)*exp (s/2)) by ring,← Real.exp_add]
      congr 2; ring
    · have he (i : ι) : s ∉ Ioc 0 (k i) := fun H => h H.1
      simp only [F,G,Set.indicator_of_notMem (he _),Set.indicator_of_notMem (show s ∉ Ioi (0:ℝ) from h),Finset.sum_const_zero,le_refl]
  have HI := integral_mono (integrable_finsetSum T fun i _ => hint i) hG H
  rw [integral_finsetSum T (fun i _ => hint i),Finset.sum_congr rfl hmass] at HI
  have hGI : ∫ s,G s = 2*b*X := by
    change (∫ s,(Ioi (0:ℝ)).indicator (fun z => b*X*exp ((-(1/2):ℝ)*z)) s)=_
    rw [integral_indicator measurableSet_Ioi,integral_const_mul,integral_exp_mul_Ioi (by norm_num)]
    simp; ring
  rw [hGI] at HI
  have htotal := hcount X hX.le
  rw [Finset.filter_eq_self.mpr (fun i hi => (hf i hi).2)] at htotal
  have hid (i : ι) (hi : i ∈ T) : 2*w i*(exp (k i/2)-1) = (2*Real.sqrt X)*(w i/Real.sqrt (f i))-2*w i := by
    dsimp [k]; rw [Real.exp_half,Real.exp_sub,Real.exp_log hX,Real.exp_log (hf _ hi).1,Real.sqrt_div hX.le]; ring
  rw [Finset.sum_congr rfl hid,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum] at HI
  apply (le_of_mul_le_mul_left (a := 2*Real.sqrt X) _ (mul_pos (by norm_num) (Real.sqrt_pos.mpr hX)))
  nlinarith only [HI,htotal,show b*(Real.sqrt X)^2=b*X by rw [Real.sq_sqrt hX.le]]

/-- Iterating the prefix bound yields the rectangular term `4√(XY)`. -/
theorem weighted_box_sqrt {ι : Type*} (T : Finset ι) (f g : ι → ℝ) {b X Y : ℝ} (hX : 0 < X) (hY : 0 < Y)
    (hf : ∀ i ∈ T,0 < f i ∧ f i ≤ X) (hg : ∀ i ∈ T,0 < g i ∧ g i ≤ Y)
    (hbox : ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
      ((T.filter (fun i => f i ≤ A ∧ g i ≤ B)).card:ℝ) ≤ b*A*B) :
    (∑ i ∈ T,1/Real.sqrt (f i*g i)) ≤ 4*b*Real.sqrt (X*Y) := by
  classical
  have hsum (B : ℝ) (hB : 0 ≤ B) :
      ∑ i ∈ T.filter (fun i => g i ≤ B),1/Real.sqrt (f i) ≤ (2*b*Real.sqrt X)*B := by
    let U := T.filter (fun i => g i ≤ B)
    have H := weighted_prefix_sqrt (b := b*B) U f (fun _ => 1) hX
      (fun i hi => hf i (Finset.mem_filter.mp hi).1) (fun A hA => by
        have hset : U.filter (fun i => f i ≤ A)=T.filter (fun i => f i ≤ A ∧ g i ≤ B) := by
          ext i; simp only [U,Finset.mem_filter]; tauto
        rw [hset,Finset.sum_const,nsmul_eq_mul,mul_one]; exact (hbox A B hA hB).trans_eq (by ring))
    exact H.trans_eq (by ring)
  have H := weighted_prefix_sqrt T g (fun i => 1/Real.sqrt (f i)) hY hg hsum
  rw [Real.sqrt_mul hX.le]
  apply le_trans _ (H.trans_eq (by ring))
  exact Finset.sum_le_sum (fun i hi => le_of_eq (by rw [Real.sqrt_mul (hf i hi).1.le]; ring))

end LonelyRunner
