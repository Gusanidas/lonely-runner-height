module

public import LonelyRunner.PackingRows

@[expose] public section

open Finset
namespace LonelyRunner

private theorem axis_two_cutoffs {X Y : ℝ} (hX : 0 < X) :
    Real.sqrt (min X Y) ≤ Real.sqrt X*min 1 (Real.sqrt (Y/X)) := by
  rw [mul_min_of_nonneg _ _ (Real.sqrt_nonneg _),mul_one,← Real.sqrt_mul hX.le, mul_div_cancel₀ _ hX.ne']
  exact le_min (Real.sqrt_le_sqrt (min_le_left _ _)) (Real.sqrt_le_sqrt (min_le_right _ _))

/-- The extra square-root gain for the axis opposite an axis center. -/
private theorem refined_axis_sum {ι : Type*} (T : Finset ι) (f : ι → ℕ) {e : ℕ} (he : e=53 ∨ e=87)
    (hlarge : ∀ i ∈ T,1270 < f i) (hs : ∀ i ∈ T,∀ j ∈ T,i ≠ j → 2^e < ratioHeight (f i) (f j))
    {c U V S : ℝ} (hc : 0 < c) (hU : 0 < U) (hV : 1270 ≤ V) (hS : 0 < S)
    (hcap : ∀ i ∈ T,c*f i ≤ S ∧ c*f i ≤ U) :
    (∑ i ∈ T,1/Real.sqrt (f i)) ≤
      (2*axisDensity e)*Real.sqrt (S/c)*min 1 (Real.sqrt (U*V/S/1270)) := by
  let X := S/c
  let Y := U/c
  have hx : 0 < X := div_pos hS hc
  have hy : 0 < Y := div_pos hU hc
  have H := separated_axis_row T f he hlarge hs (lt_min hx hy)
    (fun i hi => le_min ((le_div_iff₀ hc).mpr ((mul_comm _ _).le.trans (hcap i hi).1))
      ((le_div_iff₀ hc).mpr ((mul_comm _ _).le.trans (hcap i hi).2)))
  have hR : Y/X ≤ U*V/S/1270 := by
    change U/c/(S/c) ≤ _
    rw [div_div_div_cancel_right₀ hc.ne']
    field_simp [hS.ne']; nlinarith only [hV,mul_le_mul_of_nonneg_left hV hU.le]
  have hsmall := min_le_min_left (1:ℝ) (Real.sqrt_le_sqrt hR)
  have hc' : 0 ≤ 2*axisDensity e := by have := axisDensity_pos e; positivity
  apply H.trans
  rw [mul_assoc (2*axisDensity e) (Real.sqrt (S/c))]
  exact mul_le_mul_of_nonneg_left ((axis_two_cutoffs hx).trans (mul_le_mul_of_nonneg_left hsmall (Real.sqrt_nonneg _))) hc'

/-- The separate numerator-axis and denominator-axis estimates for a center on an axis.
The second numerator is on the other axis, where one oriented budget applies to both coordinates. -/
theorem separated_two_axis_row {ι κ : Type*} (A : Finset ι) (B : Finset κ) (f : ι → ℕ) (g : κ → ℕ)
    {e : ℕ} (he : e=53 ∨ e=87) (hA : ∀ i ∈ A,1270 < f i) (hB : ∀ i ∈ B,1270 < g i)
    (hsA : ∀ i ∈ A,∀ j ∈ A,i ≠ j → 2^e < ratioHeight (f i) (f j))
    (hsB : ∀ i ∈ B,∀ j ∈ B,i ≠ j → 2^e < ratioHeight (g i) (g j))
    {c U V S : ℝ} (hc : 0 < c) (hU : 0 < U) (hS : 0 < S)
    (hFa : ∀ i ∈ A,c*f i ≤ S ∧ (f i:ℝ) ≤ V)
    (hGa : ∀ i ∈ B,c*g i ≤ S ∧ c*g i ≤ U) :
    (∑ i ∈ A,1/Real.sqrt (f i))+(∑ i ∈ B,1/Real.sqrt (g i)) ≤
      (2*axisDensity e*(1+min 1 (Real.sqrt (U*V/S/1270))))*Real.sqrt (S/c) := by
  have HA := separated_axis_row A f he hA hsA (div_pos hS hc)
    (fun i hi => (le_div_iff₀ hc).mpr ((mul_comm _ _).le.trans (hFa i hi).1))
  have HB := separated_axis_row B g he hB hsB (div_pos hS hc)
    (fun i hi => (le_div_iff₀ hc).mpr ((mul_comm _ _).le.trans (hGa i hi).1))
  by_cases h : 1270 ≤ V
  · have H := add_le_add HA
      (refined_axis_sum B g he hB hsB hc hU h hS hGa)
    exact H.trans_eq (by ring)
  · have hempty : A=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun i hi => by
        have hf : (1270:ℝ) < f i := by exact_mod_cast hA i hi
        exact h (hf.le.trans (hFa i hi).2))
    rw [hempty,Finset.sum_empty,zero_add]
    apply HB.trans
    have H := le_min (by norm_num : (0:ℝ) ≤ 1) (Real.sqrt_nonneg (U*V/S/1270))
    have ha := axisDensity_pos e
    nlinarith only [mul_nonneg (mul_nonneg ha.le H) (Real.sqrt_nonneg (S/c))]

end LonelyRunner
