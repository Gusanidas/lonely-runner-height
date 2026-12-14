module

public import Height.Task6.ChangeMoments

/-! The two-speed term in the first-round change count. -/
@[expose] public section
noncomputable section
namespace Height.Work6

open MeasureTheory Finset
open scoped ENNReal Classical
local notation "𝕋" => UnitAddCircle

theorem shift_integral {H : ℝ} (hH : 0 < H) (f : ℝ → ℝ) :
    (∫ y, f y ∂shiftMeasure H) = intervalAverage f H 0 := by
  rw [shiftMeasure, intervalAverage, ite_eq_right hH.ne', ite_eq_right hH.ne',
    integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul,
    zero_sub, zero_add, intervalIntegral.integral_of_le (by linarith)]
  rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]; ring

theorem shift_integral_reflect {H : ℝ} (hH : 0 < H) (f : ℝ → ℝ) :
    (∫ y, f (-y) ∂shiftMeasure H) = ∫ y, f y ∂shiftMeasure H := by
  rw [shift_integral hH, shift_integral hH, intervalAverage, intervalAverage,
    ite_eq_right hH.ne', ite_eq_right hH.ne', zero_sub, zero_add,
    intervalIntegral.integral_comp_neg, neg_neg]

def endpointPair (n : ℕ) (V : Speeds) (u v : ℕ) (e f : ShiftSample → 𝕋) : Set ShiftSample :=
  e ⁻¹' retained n V u ∩ f ⁻¹' retained n V v

theorem endpointPair_meas (n : ℕ) (V : Speeds) (u v : ℕ) {e f : ShiftSample → 𝕋}
    (he : Measurable e) (hf : Measurable f) : MeasurableSet (endpointPair n V u v e f) :=
  ((measurable_retained ..).preimage he).inter ((measurable_retained ..).preimage hf)

theorem pairShift_reverse (n : ℕ) (V : Speeds) (u v : ℕ) (h : ℝ) :
    volume.real (pairShift n V u v h) = volume.real (pairShift n V v u (-h)) := by
  have he : pairShift n V u v h = shiftSet (pairShift n V v u (-h)) (h:𝕋) := by
    ext t
    simp [pairShift, shiftSet, add_assoc, and_comm]
  rw [he, shiftSet_mass]
  exact (measurable_retained ..).inter ((measurable_retained ..).preimage (by fun_prop))

theorem cross_endpoint_upper {n u v : ℕ} {V : Speeds} (hn : 2 ≤ n)
    (hV : Positive V) (hu : u ∈ V) (hv : v ∈ V) (hneq : u ≠ v)
    {H : ℝ} (hH : 0 < H) :
    (sampleMeasure H).real (endpointPair n V u v leftTime rightTime) ≤ 2*(2/(n+1:ℝ))^2 := by
  have hslice (u v : ℕ) (h : ℝ) :
      Prod.mk h ⁻¹' endpointPair n V u v leftTime rightTime = pairShift n V u v h := rfl
  by_cases huv : u < v
  · have h := pairShift_average_le hn (hV u hu) (hV v hv) hu huv hH.le
    rw [measureReal_def, sampleMeasure, Measure.prod_apply
      (endpointPair_meas n V u v leftTime_meas rightTime_meas)]
    simp_rw [hslice]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
      (ENNReal.toReal_ofReal (by positivity))
  · rw [sample_mass_integral (endpointPair_meas n V u v leftTime_meas rightTime_meas)]
    simp_rw [hslice, pairShift_reverse n V u v]
    rw [shift_integral_reflect hH (fun h => volume.real (pairShift n V v u h))]
    simp_rw [← hslice v u]
    rw [← sample_mass_integral (endpointPair_meas n V v u leftTime_meas rightTime_meas)]
    have h := pairShift_average_le hn (hV v hv) (hV u hu) hv (by omega) hH.le
    rw [measureReal_def, sampleMeasure, Measure.prod_apply
      (endpointPair_meas n V v u leftTime_meas rightTime_meas)]
    simp_rw [hslice]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
      (ENNReal.toReal_ofReal (by positivity))

theorem surviving_pair_upper {n u v : ℕ} {V : Speeds} (hn : 2^32 ≤ n)
    (hV : Positive V) (hu : u ∈ V) (hv : v ∈ V) (hneq : u ≠ v)
    {H : ℝ} (hH : 0 < H) :
    (sampleMeasure H).real (surviving n V u ∩ surviving n V v) ≤ 8*(2/(n+1:ℝ))^2 := by
  let μ := sampleMeasure H
  have : IsFiniteMeasure (shiftMeasure H) := ⟨by rw [shiftMeasure_univ hH.le]; simp⟩
  have : IsFiniteMeasure μ := inferInstanceAs
    (IsFiniteMeasure ((shiftMeasure H).prod (volume : Measure 𝕋)))
  let A := endpointPair n V u v leftTime leftTime
  let B := endpointPair n V u v leftTime rightTime
  let C := endpointPair n V v u leftTime rightTime
  let D := endpointPair n V u v rightTime rightTime
  have hsub : surviving n V u ∩ surviving n V v ⊆ (A ∪ B) ∪ (C ∪ D) := by
    intro s hs
    simp only [A, B, C, D, endpointPair, Set.mem_union, Set.mem_inter_iff,
      Set.mem_preimage] at ⊢
    simp only [surviving, Set.mem_union, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_preimage] at hs
    tauto
  have hUV : {u,v} ⊆ V := by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
  have hh : (retained n V u ∩ retained n V v) = simultaneous n V {u,v} := by
    ext; simp [mem_simultaneous]
  have hm : MeasurableSet (retained n V u ∩ retained n V v) :=
    (measurable_retained ..).inter (measurable_retained ..)
  have ha : μ.real A ≤ 2*(2/(n+1:ℝ))^2 := by
    change ((shiftMeasure H).prod volume).real (leftTime ⁻¹' (retained n V u ∩ retained n V v)) ≤ _
    rw [(endpoint_preserving hH.le).1.measureReal_preimage hm.nullMeasurableSet, hh]
    exact zero_overlap hn hV _ hUV (by simp [hneq])
  have hd : μ.real D ≤ 2*(2/(n+1:ℝ))^2 := by
    change ((shiftMeasure H).prod volume).real (rightTime ⁻¹' (retained n V u ∩ retained n V v)) ≤ _
    rw [(endpoint_preserving hH.le).2.measureReal_preimage hm.nullMeasurableSet, hh]
    exact zero_overlap hn hV _ hUV (by simp [hneq])
  have hb : μ.real B ≤ 2*(2/(n+1:ℝ))^2 :=
    cross_endpoint_upper (by omega) hV hu hv hneq hH
  have hc : μ.real C ≤ 2*(2/(n+1:ℝ))^2 :=
    cross_endpoint_upper (by omega) hV hv hu hneq.symm hH
  have h := (measureReal_mono (μ := μ) hsub (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le A B) (measureReal_union_le C D)))
  linarith only [h, ha, hb, hc, hd]

private theorem surviving_subset_raw {n : ℕ} {V : Speeds} (v : ℕ) :
    surviving n V v ⊆ rawChange n v := by
  have hs := retained_subset_blocked n V v
  intro s hs'
  simp only [surviving, Set.mem_union, Set.mem_sdiff, Set.mem_preimage] at hs'
  simp only [rawChange, symmDiff_def, Set.mem_union, Set.mem_sdiff, Set.mem_preimage]
  exact hs'.imp (fun a => ⟨hs a.1,a.2⟩) (fun a => ⟨hs a.1,a.2⟩)

theorem changeMass_le_one (s : Set 𝕋) (h : 𝕋) : changeMass s h ≤ 1 := by
  unfold changeMass
  exact (measureReal_mono (μ := (volume : Measure 𝕋)) (Set.subset_univ _)
    (measure_ne_top _ _)).trans (by simp [measureReal_def])

theorem changeMass_prod_integrable (n u v : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    Integrable (fun h : ℝ => changeMass (blocked (n+1) u) (h:𝕋) *
      changeMass (blocked (n+1) v) (h:𝕋)) (shiftMeasure H) := by
  have : IsFiniteMeasure (shiftMeasure H) := ⟨by rw [shiftMeasure_univ hH]; simp⟩
  have hm (w : ℕ) : Continuous (fun h : ℝ => changeMass (blocked (n+1) w) (h:𝕋)) :=
    (change_mass_blocked_continuous ..).comp (AddCircle.continuous_mk' 1)
  apply (integrable_const (1:ℝ)).mono' ((hm u).mul (hm v)).aestronglyMeasurable
  filter_upwards with h
  change ‖changeMass (blocked (n+1) u) (h:𝕋) *
    changeMass (blocked (n+1) v) (h:𝕋)‖ ≤ 1
  rw [Real.norm_of_nonneg (mul_nonneg (show 0 ≤ changeMass _ _ from measureReal_nonneg)
    (show 0 ≤ changeMass _ _ from measureReal_nonneg))]
  calc
    _ ≤ 1 * changeMass (blocked (n+1) v) (h:𝕋) :=
      mul_le_mul_of_nonneg_right (changeMass_le_one ..) measureReal_nonneg
    _ ≤ 1 := by rw [one_mul]; exact changeMass_le_one ..

theorem surviving_pair_nonexceptional {n X J x d u v : ℕ} {V : Speeds}
    {β : ℝ} {b : Vec d} (p : Model.Params n X J β) (hx : X ≤ x)
    (hu : 0 < u) (hv : 0 < v) (huv : u ≠ v) (he : ¬ Model.Exceptional b x {u,v})
    {H : ℝ} (hH : 0 ≤ H) :
    (sampleMeasure H).real (surviving n V u ∩ surviving n V v) ≤
      (∫ h : ℝ, changeMass (blocked (n+1) u) (h:𝕋) *
        changeMass (blocked (n+1) v) (h:𝕋) ∂shiftMeasure H) + (n:ℝ)⁻¹^12 := by
  have : IsFiniteMeasure (shiftMeasure H) := ⟨by rw [shiftMeasure_univ hH]; simp⟩
  have : IsFiniteMeasure (sampleMeasure H) := inferInstanceAs
    (IsFiniteMeasure ((shiftMeasure H).prod (volume : Measure 𝕋)))
  let E := rawChange n u ∩ rawChange n v
  have hE : MeasurableSet E := (rawChange_meas ..).inter (rawChange_meas ..)
  have hj := changeMass_prod_integrable n u v hH
  refine (measureReal_mono (Set.inter_subset_inter (surviving_subset_raw u)
    (surviving_subset_raw v)) (measure_ne_top _ _)).trans ?_
  have hconst : (∫ _h : ℝ, (n:ℝ)⁻¹^12 ∂shiftMeasure H) = (n:ℝ)⁻¹^12 := by
    simp [integral_const, measureReal_def, shiftMeasure_univ hH]
  rw [sample_mass_integral hE, ← hconst, ← integral_add hj (integrable_const _)]
  apply integral_mono (sample_mass_integrable hH hE) (hj.add (integrable_const _))
  intro h
  have hs : Prod.mk h ⁻¹' E = changeSet (blocked (n+1) u) (h:𝕋) ∩
      changeSet (blocked (n+1) v) (h:𝕋) := by
    change Prod.mk h ⁻¹' (rawChange n u ∩ rawChange n v) = _
    rw [Set.preimage_inter, rawChange_slice, rawChange_slice]
  simpa only [hs, Pi.add_apply] using change_pair_independent p hx hu hv huv he (h:𝕋)

end Height.Work6
