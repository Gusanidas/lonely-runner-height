module

public import LonelyRunner.Sawtooth

@[expose] public section

open MeasureTheory Set

namespace LonelyRunner

variable {ι : Type*}

noncomputable def mixtureDeviation (I : Finset ι) (w A B : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ I, w i * (A i/B i * sawtoothVariance (B i*t) - sawtoothVariance (A i*t))

noncomputable def mixtureSlope (I : Finset ι) (w A B : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ I, (w i*A i) * (Int.fract (A i*t) - Int.fract (B i*t))

private theorem fract_scaled_integrable {c : ℝ} (hc : 0 ≤ c) (u v : ℝ) :
    IntervalIntegrable (fun t => Int.fract (c*t)) volume u v := by
  have hm : Monotone (fun t : ℝ => (⌊c*t⌋ : ℝ)) := fun _ _ h =>
    Int.cast_le.mpr (Int.floor_mono (mul_le_mul_of_nonneg_left h hc))
  exact (show Continuous (fun t : ℝ => c*t) by fun_prop).intervalIntegrable u v |>.sub hm.intervalIntegrable

private theorem centered_scaled (c : ℝ) (hc : 0 < c) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (∫ t in u..v, (Int.fract (c*t)-1/2)) =
      (sawtoothVariance (c*u) - sawtoothVariance (c*v))/(2*c) := by
  have h := intervalIntegral.integral_comp_mul_left (a := u) (b := v)
    (fun z : ℝ => Int.fract z - 1/2) hc.ne'
  rw [integral_fract_centered (mul_nonneg hc.le hu) (mul_nonneg hc.le hv), smul_eq_mul] at h
  rw [h]; ring

private theorem deviation_one (A B : ℝ) (hA : 0 < A) (hB : 0 < B) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (A/B*sawtoothVariance (B*v)-sawtoothVariance (A*v)) -
      (A/B*sawtoothVariance (B*u)-sawtoothVariance (A*u)) =
      2*A*∫ t in u..v, (Int.fract (A*t)-Int.fract (B*t)) := by
  have hfun (t : ℝ) : Int.fract (A*t)-Int.fract (B*t) =
      (Int.fract (A*t)-1/2) - (Int.fract (B*t)-1/2) := by ring
  simp_rw [hfun]
  rw [intervalIntegral.integral_sub ((fract_scaled_integrable hA.le u v).sub intervalIntegrable_const)
    ((fract_scaled_integrable hB.le u v).sub intervalIntegrable_const),
    centered_scaled _ hA hu hv, centered_scaled _ hB hu hv]; field_simp; ring

/-- The averaged periodic correction is the integral of a finite sum of fractional parts. -/
theorem mixtureDeviation_sub (I : Finset ι) (w A B : ι → ℝ)
    (hA : ∀ i ∈ I, 0 < A i) (hB : ∀ i ∈ I, 0 < B i) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    mixtureDeviation I w A B v - mixtureDeviation I w A B u =
      2 * ∫ t in u..v, mixtureSlope I w A B t := by
  unfold mixtureDeviation mixtureSlope
  rw [← Finset.sum_sub_distrib, intervalIntegral.integral_finsetSum, Finset.mul_sum]
  · apply Finset.sum_congr rfl; intro i hi
    rw [← mul_sub, deviation_one _ _ (hA _ hi) (hB _ hi) hu hv, intervalIntegral.integral_const_mul]; ring
  · intro i hi
    exact ((fract_scaled_integrable (hA _ hi).le u v).sub (fract_scaled_integrable (hB _ hi).le u v)).const_mul _

theorem mixtureSlope_integrable (I : Finset ι) (w A B : ι → ℝ)
    (hA : ∀ i ∈ I, 0 < A i) (hB : ∀ i ∈ I, 0 < B i) (u v : ℝ) :
    IntervalIntegrable (mixtureSlope I w A B) volume u v := by
  rw [show mixtureSlope I w A B = ∑ i ∈ I, (fun t => (w i*A i)*(Int.fract (A i*t)-Int.fract (B i*t))) by funext t; simp [mixtureSlope]]
  exact IntervalIntegrable.sum I
    (fun i hi => ((fract_scaled_integrable (hA _ hi).le u v).sub
      (fract_scaled_integrable (hB _ hi).le u v)).const_mul (w i*A i))

/-- A slope bound gives the corresponding bound on every divided difference. -/
theorem mixtureDeviation_sub_le (I : Finset ι) (w A B : ι → ℝ)
    (hA : ∀ i ∈ I, 0 < A i) (hB : ∀ i ∈ I, 0 < B i) {u v c : ℝ} (hu : 0 ≤ u) (huv : u ≤ v)
    (h : ∀ t ∈ Icc u v, mixtureSlope I w A B t ≤ c*t) :
    mixtureDeviation I w A B v - mixtureDeviation I w A B u ≤ c*(v^2-u^2) := by
  rw [mixtureDeviation_sub I w A B hA hB hu (hu.trans huv)]
  have hi := mixtureSlope_integrable I w A B hA hB u v
  have he := intervalIntegral.integral_mono_on huv hi ((show Continuous (fun t : ℝ => c*t) by fun_prop).intervalIntegrable u v) h
  rw [intervalIntegral.integral_const_mul, integral_id] at he; linarith

/-- The oscillation bound used when both reduced speeds are large. -/
theorem mixtureDeviation_osc (I : Finset ι) (w A B : ι → ℝ) (hw : ∀ i ∈ I, 0 ≤ w i)
    (hA : ∀ i ∈ I, 0 < A i) (hAB : ∀ i ∈ I, A i ≤ B i) (hs : ∑ i ∈ I, w i = 1) (u v : ℝ) :
    mixtureDeviation I w A B v - mixtureDeviation I w A B u ≤ 1/2 := by
  have H (t : ℝ) : 0 ≤ sawtoothVariance t ∧ sawtoothVariance t ≤ 1/4 := by
    dsimp [sawtoothVariance]; exact ⟨mul_nonneg (Int.fract_nonneg _) (by linarith [Int.fract_lt_one t]), by nlinarith [sq_nonneg (Int.fract t-1/2)]⟩
  rw [mixtureDeviation, mixtureDeviation, ← Finset.sum_sub_distrib, show (1/2:ℝ) = (∑ i ∈ I, w i)*(1/2) by rw [hs]; ring, Finset.sum_mul]
  apply Finset.sum_le_sum; intro i hi; rw [← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (hw _ hi)
  have hr : 0 ≤ A i / B i := div_nonneg (hA _ hi).le ((hA _ hi).le.trans (hAB _ hi))
  have hr' : A i / B i ≤ 1 := (div_le_one ((hA _ hi).trans_le (hAB _ hi))).mpr (hAB _ hi)
  nlinarith [mul_nonneg hr (H (B i*u)).1, mul_le_mul hr' (H (B i*v)).2 (H _).1 zero_le_one,
    (H (A i*u)).2, (H (A i*v)).1]

end LonelyRunner
