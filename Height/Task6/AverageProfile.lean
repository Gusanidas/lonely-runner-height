module

public import Height.Task6.Profile
public import Mathlib.MeasureTheory.Integral.Prod

/-! The total mass and peak of the shifted interval overlap profile. -/
@[expose] public section
noncomputable section
namespace Height.Work6

open MeasureTheory
open scoped ENNReal

def shiftMeasure (H : ℝ) : Measure ℝ :=
  if H = 0 then Measure.dirac 0
  else ENNReal.ofReal (1/(2*H)) • volume.restrict (Set.Icc (-H) H)

theorem shiftMeasure_univ {H : ℝ} (hH : 0 ≤ H) :
    shiftMeasure H Set.univ = 1 := by
  rcases hH.eq_or_lt with rfl | hp
  · simp [shiftMeasure]
  · rw [shiftMeasure, ite_eq_right hp.ne', smul_apply, Measure.restrict_apply_univ,
      Real.volume_Icc, smul_eq_mul, ← ENNReal.ofReal_mul (by positivity)]
    have h : H - -H = 2*H := by ring
    rw [h, one_div_mul_cancel (by positivity), ENNReal.ofReal_one]

theorem lintegral_translate_average (ν : Measure ℝ) [SFinite ν]
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ x, ∫⁻ y, f (x-y) ∂ν) = (∫⁻ x, f x) * ν Set.univ := by
  rw [lintegral_lintegral_swap (by
    exact (hf.comp (by fun_prop : Measurable (fun z : ℝ × ℝ => z.1-z.2))).aemeasurable)]
  have h (y : ℝ) : (∫⁻ x, f (x-y)) = ∫⁻ x, f x := by
    simpa only [Function.comp_def, sub_eq_add_neg] using
      (measurePreserving_add_right (volume : Measure ℝ) (-y)).lintegral_comp hf
  simp_rw [h, lintegral_const]

theorem lintegral_intervalProfile {a b : ℝ} :
    (∫⁻ x, ENNReal.ofReal (intervalProfile a b x)) = ENNReal.ofReal (2*a) * ENNReal.ofReal (2*b) := by
  let A := Set.Icc (-a) a
  let B := Set.Icc (-b) b
  have hA : MeasurableSet A := measurableSet_Icc
  have hB : MeasurableSet B := measurableSet_Icc
  have he (x : ℝ) : ENNReal.ofReal (intervalProfile a b x) =
      ∫⁻ y in A, B.indicator (fun _ => (1:ℝ≥0∞)) (x-y) := by
    have hpre : (fun y : ℝ => x-y) ⁻¹' B = Set.Icc (x-b) (x+b) := by
      ext y
      change (-b ≤ x-y ∧ x-y ≤ b) ↔ (x-b ≤ y ∧ y ≤ x+b)
      constructor <;> intro h <;> exact ⟨by linarith [h.1, h.2], by linarith [h.1, h.2]⟩
    rw [← intervalProfile_mass, ← hpre, Set.inter_comm,
      ← Measure.restrict_apply (hB.preimage (by fun_prop))]
    rw [← lintegral_indicator_one (hB.preimage (by fun_prop))]
    rfl
  simp_rw [he]
  rw [lintegral_translate_average (volume.restrict A) (measurable_const.indicator hB),
    lintegral_indicator hB, setLIntegral_one, Measure.restrict_apply_univ]
  simp only [A, B, Real.volume_Icc, sub_neg_eq_add]
  rw [mul_comm, two_mul, two_mul]

theorem intervalAverage_eq_lintegral {f : ℝ → ℝ} (hf : Continuous f)
    (hfn : ∀ x, 0 ≤ f x) {H : ℝ} (hH : 0 ≤ H) (x : ℝ) :
    ENNReal.ofReal (intervalAverage f H x) =
      ∫⁻ y, ENNReal.ofReal (f (x-y)) ∂shiftMeasure H := by
  have hmeas : Measurable (fun y => ENNReal.ofReal (f (x-y))) :=
    (hf.comp (continuous_const.sub continuous_id)).measurable.ennreal_ofReal
  rcases hH.eq_or_lt with rfl | hp
  · simp [intervalAverage, shiftMeasure, lintegral_dirac' _ hmeas]
  · rw [intervalAverage, ite_eq_right hp.ne', shiftMeasure, ite_eq_right hp.ne',
      lintegral_smul_measure]
    have hp' : 0 < 2*H := by positivity
    have hchange := intervalIntegral.integral_comp_sub_left (a := -H) (b := H) f x
    rw [sub_neg_eq_add] at hchange
    rw [← hchange, div_eq_inv_mul, ENNReal.ofReal_mul (by positivity), one_div]
    have hI : IntervalIntegrable (fun y => f (x-y)) volume (-H) H :=
      (hf.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
    rw [intervalIntegral.integral_of_le (by linarith : -H ≤ H),
      ofReal_integral_eq_lintegral_ofReal
        (hI.1) (Filter.Eventually.of_forall fun _ => hfn _)]
    have hAE : Set.Ioc (-H) H =ᵐ[(volume : Measure ℝ)] Set.Icc (-H) H :=
      Ioc_ae_eq_Icc
    rw [Measure.restrict_congr_set hAE, smul_eq_mul]

theorem lintegral_averageProfile {a b H : ℝ} (hH : 0 ≤ H) :
    (∫⁻ x, ENNReal.ofReal (intervalAverage (intervalProfile a b) H x)) =
      ENNReal.ofReal (2*a) * ENNReal.ofReal (2*b) := by
  have : IsFiniteMeasure (shiftMeasure H) := ⟨by rw [shiftMeasure_univ hH]; simp⟩
  simp_rw [intervalAverage_eq_lintegral (intervalProfile_continuous a b)
    (intervalProfile_nonneg a b) hH]
  rw [lintegral_translate_average (shiftMeasure H)
    ((intervalProfile_continuous a b).measurable.ennreal_ofReal),
    shiftMeasure_univ hH, mul_one, lintegral_intervalProfile]

theorem averageProfile_peak {a b H x : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hH : 0 ≤ H) :
    ENNReal.ofReal (intervalAverage (intervalProfile a b) H x) ≤
      ENNReal.ofReal (min (2*a) (2*b)) := by
  rw [intervalAverage_eq_lintegral (intervalProfile_continuous a b)
    (intervalProfile_nonneg a b) hH]
  calc
    _ ≤ ∫⁻ _y, ENNReal.ofReal (min (2*a) (2*b)) ∂shiftMeasure H := by
      apply lintegral_mono fun y => ENNReal.ofReal_le_ofReal ?_
      unfold intervalProfile
      exact max_le (le_min (by positivity) (by positivity))
        (le_min (min_le_left _ _) ((min_le_right _ _).trans (min_le_left _ _)))
    _ = _ := by rw [lintegral_const, shiftMeasure_univ hH, mul_one]

end Height.Work6
