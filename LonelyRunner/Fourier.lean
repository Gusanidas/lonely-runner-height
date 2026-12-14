module

public import LonelyRunner.Circle
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

open MeasureTheory MeasureTheory.Measure Set Real

namespace LonelyRunner

private noncomputable def phase (k : ℕ) (x : UnitAddCircle) : ℂ :=
  AddCircle.toCircle (k • x)

private theorem phase_add (k : ℕ) (x y : UnitAddCircle) :
    phase k (x + y) = phase k x * phase k y := by
  simp [phase, smul_add, AddCircle.toCircle_add]

private theorem continuous_phase (k : ℕ) : Continuous (phase k) :=
  continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp (continuous_id.nsmul k))

private theorem integral_of_shift {f : UnitAddCircle → ℂ} {u : UnitAddCircle} {c : ℂ}
    (hc : c ≠ 1) (hf : ∀ t, f (t + u) = c * f t) : ∫ t, f t = 0 := by
  have he := integral_add_right_eq_self (μ := (volume : Measure UnitAddCircle)) f u
  simp_rw [hf, integral_const_mul] at he
  exact (mul_eq_zero.mp (show (c - 1) * (∫ t, f t) = 0 by rw [sub_mul, one_mul, he, sub_self])).resolve_left
    (sub_ne_zero.mpr hc)

private theorem phase_shift_ne_one {k v : ℕ} (hk : 0 < k) (hkv : k < v) :
    phase k (((v : ℝ)⁻¹ : ℝ) : UnitAddCircle) ≠ 1 := by
  intro hc
  have hcast : ((k : ℝ) / v : ℝ) ∈ Ico 0 1 :=
    ⟨by positivity, (div_lt_one (by exact_mod_cast (hk.trans hkv))).mpr (by exact_mod_cast hkv)⟩
  have h0 := AddCircle.coe_eq_zero_iff_of_mem_Ico hcast
  have hphase : (AddCircle.toCircle (((k : ℝ) / v : ℝ) : UnitAddCircle)) = 1 := by
    apply Subtype.ext
    change (AddCircle.toCircle _ : ℂ) = 1
    simpa only [phase, ← AddCircle.coe_nsmul, nsmul_eq_mul, ← div_eq_mul_inv] using hc
  rw [← AddCircle.toCircle_zero (T := 1)] at hphase
  have := h0.mp (AddCircle.injective_toCircle one_ne_zero hphase)
  have hp : (0 : ℝ) < k / v := div_pos (by exact_mod_cast hk) (by exact_mod_cast (hk.trans hkv))
  linarith

private theorem integral_badArc_phase_of_lt {k v : ℕ} (hk : 0 < k) (hkv : k < v) (d : ℝ) :
    ∫ t, (badArc v d).indicator (phase k) t = 0 := by
  let u := (((v : ℝ)⁻¹ : ℝ) : UnitAddCircle)
  have hv : (v : ℝ) ≠ 0 := by exact_mod_cast (hk.trans hkv).ne'
  have hu : v • u = 0 := by
    dsimp [u]; rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_inv_cancel₀ hv, AddCircle.coe_period]
  apply integral_of_shift (u := u) (phase_shift_ne_one hk hkv)
  intro t
  classical
  have hmem : t + u ∈ badArc v d ↔ t ∈ badArc v d := by simp [badArc, smul_add, hu]
  by_cases ht : t ∈ badArc v d
  · rw [indicator_of_mem (hmem.mpr ht), indicator_of_mem ht, phase_add, mul_comm]
  · rw [indicator_of_notMem (mt hmem.mp ht), indicator_of_notMem ht, mul_zero]

private theorem integral_phase (k : ℕ) (hk : 0 < k) : ∫ t, phase k t = 0 := by
  apply integral_of_shift (phase_shift_ne_one hk (Nat.lt_succ_self k))
  intro t
  rw [phase_add, mul_comm]

private theorem integral_badArc_phase_self {v : ℕ} (hv : 0 < v) {d : ℝ}
    (hd : 0 ≤ d) (hd' : d < 1 / 2) :
    ∫ t, (badArc v d).indicator (fun z => (phase v z).re) t = sin (2 * π * d) / π := by
  classical
  let B : Set UnitAddCircle := {z | ‖z‖ ≤ d}
  let f : UnitAddCircle → ℝ := B.indicator (fun z => (AddCircle.toCircle z : ℂ).re)
  have hB : MeasurableSet B := (isClosed_le continuous_norm continuous_const).measurableSet
  have hf : Measurable f := (Complex.continuous_re.comp
    (continuous_subtype_val.comp AddCircle.continuous_toCircle)).measurable.indicator hB
  have hex : ∀ t, (badArc v d).indicator (fun z => (phase v z).re) t = f (v • t) := by
    intro t
    by_cases h : v • t ∈ B
    · rw [indicator_of_mem (show t ∈ badArc v d from h)]; exact (indicator_of_mem h (fun z : UnitAddCircle => (AddCircle.toCircle z : ℂ).re)).symm
    · rw [indicator_of_notMem (show t ∉ badArc v d from h)]; exact (indicator_of_notMem h (fun z : UnitAddCircle => (AddCircle.toCircle z : ℂ).re)).symm
  simp_rw [hex]
  have hmap := integral_map (preserving_mul hv).measurable.aemeasurable
    (hf.aestronglyMeasurable (μ := (volume : Measure UnitAddCircle).map fun t => v • t))
  rw [(preserving_mul hv).map_eq] at hmap
  rw [← hmap, ← AddCircle.integral_preimage 1 (-(1/2)) f]
  let I : Set ℝ := Ioc (-(1/2)) (-(1/2) + 1)
  have hs : Icc (-d) d ⊆ I := by
    intro x hx; exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have he : EqOn (fun x : ℝ => f (x : UnitAddCircle))
      ((Icc (-d) d).indicator (fun x => cos (2 * π * x))) I := by
    intro x hx
    have hab : |x| ≤ |(1 : ℝ)| / 2 := by rw [abs_one, abs_le]; exact ⟨hx.1.le, by linarith [hx.2]⟩
    have hb : (x : UnitAddCircle) ∈ B ↔ x ∈ Icc (-d) d := by
      change ‖(x : UnitAddCircle)‖ ≤ d ↔ _; rw [(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr hab, abs_le]; rfl
    by_cases h : x ∈ Icc (-d) d
    · simp only [f, indicator_of_mem (hb.mpr h), indicator_of_mem h, AddCircle.toCircle_apply_mk, div_one,
        Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    · simp only [f, indicator_of_notMem (mt hb.mp h), indicator_of_notMem h]
  rw [setIntegral_congr_fun (s := I) measurableSet_Ioc he, setIntegral_indicator measurableSet_Icc,
    inter_eq_right.mpr hs, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -d ≤ d),
    intervalIntegral.integral_comp_mul_left Real.cos (by positivity : 2 * π ≠ 0), integral_cos,
    mul_neg, sin_neg, smul_eq_mul]
  field_simp
  ring

private theorem real_moment_of_lt {k v : ℕ} (hk : 0 < k) (hv : k < v) (d : ℝ) :
    ∫ t, (badArc v d).indicator (fun z => (phase k z).re) t = 0 := by
  classical
  have he (t : UnitAddCircle) :
      (badArc v d).indicator (fun z => (phase k z).re) t =
      RCLike.re ((badArc v d).indicator (phase k) t) := by
    by_cases h : t ∈ badArc v d <;> simp [h]
  simp_rw [he]
  rw [integral_re ((continuous_phase k).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _ ) |>.indicator (measurableSet_badArc _ _)),
    integral_badArc_phase_of_lt hk hv]
  rfl

/-- The least speed detects uncovered time at every radius below one half. -/
theorem fourier_uncovered_bound {V : Finset ℕ} (hV : V.Nonempty)
    (hpos : ∀ v ∈ V, 0 < v) {d : ℝ} (hd : 0 ≤ d) (hd' : d < 1 / 2) :
    1 - 2 * d * V.card + sin (2 * π * d) / π ≤ 2 * (volume (uncovered V d)).toReal := by
  classical
  let k := V.min' hV
  have hkV : k ∈ V := V.min'_mem hV
  have hk := hpos k hkV
  let w := fun t : UnitAddCircle => 1 - (phase k t).re
  have hwc : Continuous w := continuous_const.sub (Complex.continuous_re.comp (continuous_phase k))
  have hw : Integrable w := hwc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hrei : Integrable (fun t => (phase k t).re) :=
    (Complex.continuous_re.comp (continuous_phase k)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hrphase : ∫ t, (phase k t).re = 0 := by
    change (∫ t, RCLike.re (phase k t)) = 0
    rw [integral_re ((continuous_phase k).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      integral_phase k hk]
    rfl
  have hw1 : ∫ t, w t = 1 := by
    simp [w, integral_sub (integrable_const _) hrei, hrphase, Measure.real]
  have hwRange (t : UnitAddCircle) : 0 ≤ w t ∧ w t ≤ 2 := by
    have hh := Complex.abs_re_le_norm (phase k t)
    rw [show ‖phase k t‖ = 1 from Circle.norm_coe _] at hh
    dsimp [w]; obtain ⟨hl,hu⟩ := abs_le.mp hh; constructor <;> linarith
  let S := safeCircle V d
  have hS : MeasurableSet S := measurableSet_safeCircle V d
  let B v := badArc v d
  have hB (v : ℕ) : MeasurableSet (B v) := measurableSet_badArc v d
  have hmajor : ∀ t, w t ≤ S.indicator (fun _ => (2 : ℝ)) t +
      ∑ v ∈ V, (B v).indicator w t := by
    intro t
    have hnn (v : ℕ) : 0 ≤ (B v).indicator w t := indicator_nonneg (fun _ _ => (hwRange _).1) _
    by_cases h : t ∈ S
    · rw [indicator_of_mem h]; exact (hwRange t).2.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun v _ => hnn v))
    · rw [indicator_of_notMem h, zero_add]
      change ¬∀ v ∈ V, d < ‖v • t‖ at h
      push Not at h
      obtain ⟨v,hv,ht⟩ := h
      exact (le_of_eq (indicator_of_mem (show t ∈ B v from ht) w).symm).trans
        (Finset.single_le_sum (fun j _ => hnn j) hv)
  have hi := integral_mono hw (((integrable_const _).indicator hS).add
    (integrable_finsetSum V fun v _ => hw.indicator (hB v))) hmajor
  simp only [Pi.add_apply] at hi
  rw [hw1, integral_add ((integrable_const _).indicator hS)
    (integrable_finsetSum V fun v _ => hw.indicator (hB v)), integral_indicator_const _ hS,
    integral_finsetSum V fun v _ => hw.indicator (hB v)] at hi
  have hb (v : ℕ) (hv : v ∈ V) :
      ∫ t, (B v).indicator w t = 2*d - (if v = k then sin (2*π*d)/π else 0) := by
    have he (t : UnitAddCircle) : (B v).indicator w t =
        (B v).indicator (fun _ => (1 : ℝ)) t - (B v).indicator (fun z => (phase k z).re) t := by
      by_cases h : t ∈ B v <;> simp [h, w]
    simp_rw [he]
    rw [integral_sub ((integrable_const _).indicator (hB _)) (hrei.indicator (hB _)),
      integral_indicator_const _ (hB _)]
    simp only [Measure.real, B, volume_badArc (hpos v hv), min_eq_right (by linarith : 2*d ≤ 1),
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*d), smul_eq_mul, mul_one]
    by_cases h : v = k
    · subst v; simp [integral_badArc_phase_self hk hd hd']
    · have hlt : k < v := lt_of_le_of_ne (Finset.min'_le _ _ hv) (Ne.symm h)
      simp [h, real_moment_of_lt hk hlt d]
  rw [Finset.sum_congr rfl hb, Finset.sum_sub_distrib] at hi
  simp [hkV, smul_eq_mul, Measure.real] at hi
  rw [volume_uncovered]; dsimp [S] at hi
  linarith

end LonelyRunner
