module

public import Height.Task6.ChangeCount

/-! The first and second factorial moments of surviving changes. -/
@[expose] public section
noncomputable section
namespace Height.Work6

open MeasureTheory Finset
open scoped ENNReal symmDiff Classical
local notation "𝕋" => UnitAddCircle

def sampleMeasure (H : ℝ) : Measure ShiftSample := (shiftMeasure H).prod volume

def rawChange (n v : ℕ) : Set ShiftSample :=
  (leftTime ⁻¹' blocked (n+1) v) ∆ (rightTime ⁻¹' blocked (n+1) v)

theorem rawChange_meas (n v : ℕ) : MeasurableSet (rawChange n v) := by
  have h1 := (measurable_blocked (n+1) v).preimage leftTime_meas
  have h2 := (measurable_blocked (n+1) v).preimage rightTime_meas
  exact (h1.diff h2).union (h2.diff h1)

theorem rawChange_slice (n v : ℕ) (h : ℝ) :
    Prod.mk h ⁻¹' rawChange n v = changeSet (blocked (n+1) v) (h:𝕋) := by
  ext; rfl

theorem sample_mass_integral {E : Set ShiftSample} (hE : MeasurableSet E) (H : ℝ) :
    (sampleMeasure H).real E = ∫ h, volume.real (Prod.mk h ⁻¹' E) ∂shiftMeasure H := by
  rw [sampleMeasure, measureReal_def, Measure.prod_apply hE]
  exact (integral_toReal (measurable_measure_prodMk_left hE).aemeasurable
    (Filter.Eventually.of_forall fun _ => measure_lt_top _ _)).symm

theorem sample_mass_meas {E : Set ShiftSample} (hE : MeasurableSet E) :
    Measurable (fun h => (volume : Measure 𝕋).real (Prod.mk h ⁻¹' E)) :=
  (measurable_measure_prodMk_left hE).ennreal_toReal

theorem sample_mass_integrable {H : ℝ} (hH : 0 ≤ H) {E : Set ShiftSample} (hE : MeasurableSet E) :
    Integrable (fun h => (volume : Measure 𝕋).real (Prod.mk h ⁻¹' E)) (shiftMeasure H) := by
  have : IsFiniteMeasure (shiftMeasure H) := ⟨by rw [shiftMeasure_univ hH]; simp⟩
  refine (integrable_const (1:ℝ)).mono' (sample_mass_meas hE).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => ?_)
  rw [Real.norm_of_nonneg measureReal_nonneg]
  exact (measureReal_mono (Set.subset_univ _)).trans (by simp [measureReal_def])

theorem rawChange_loss {n v : ℕ} {V : Speeds} {H : ℝ} (hH : 0 ≤ H) :
    (sampleMeasure H).real (rawChange n v) ≤ (sampleMeasure H).real (surviving n V v) +
      2*volume.real (dropSet n V v) := by
  have : IsFiniteMeasure (shiftMeasure H) := ⟨by rw [shiftMeasure_univ hH]; simp⟩
  have : IsFiniteMeasure (sampleMeasure H) := inferInstanceAs
    (IsFiniteMeasure ((shiftMeasure H).prod (volume : Measure 𝕋)))
  have hD : MeasurableSet (dropSet n V v) := (measurable_blocked ..).diff (measurable_retained ..)
  have hsub : rawChange n v ⊆ surviving n V v ∪
      (leftTime ⁻¹' dropSet n V v ∪ rightTime ⁻¹' dropSet n V v) := by
    intro s hs
    simp only [rawChange, symmDiff_def, surviving, dropSet, Set.mem_union, Set.mem_sdiff,
      Set.mem_preimage] at hs ⊢
    tauto
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl ((measureReal_union_le _ _).trans_eq ?_)))
  change ((shiftMeasure H).prod volume).real (leftTime ⁻¹' dropSet n V v) +
    ((shiftMeasure H).prod volume).real (rightTime ⁻¹' dropSet n V v) = _
  rw [(endpoint_preserving hH).1.measureReal_preimage hD.nullMeasurableSet,
    (endpoint_preserving hH).2.measureReal_preimage hD.nullMeasurableSet]
  ring

theorem card_filter_eq_sum_indicator {ι α : Type*} (F : Finset ι) (E : ι → Set α) (s : α) :
    ((F.filter fun i => s ∈ E i).card : ℝ) =
      ∑ i ∈ F, (E i).indicator (fun _ => (1:ℝ)) s := by
  rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
  exact sum_congr rfl fun i _ => by simp [Set.indicator_apply]

theorem integral_count_indicator {ι α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] (F : Finset ι) (E : ι → Set α) (hE : ∀ i ∈ F, MeasurableSet (E i)) :
    (∫ s, ((F.filter fun i => s ∈ E i).card : ℝ) ∂μ) = ∑ i ∈ F, μ.real (E i) := by
  simp_rw [card_filter_eq_sum_indicator]
  rw [integral_finsetSum _ (fun i hi => (integrable_const (1:ℝ)).indicator (hE i hi))]
  exact sum_congr rfl fun i hi => integral_indicator_one (hE i hi)

theorem integral_surviving_count {n : ℕ} {V : Speeds} (hn : 1 ≤ n) (hV : Valid (n+1) V)
    {H : ℝ} (hH : 0 ≤ H) :
    (∫ h, changeRate n V (h:𝕋) ∂shiftMeasure H) -
      2*(2*n/(n+1:ℝ) - ∑ v ∈ V, volume.real (retained n V v)) ≤
      ∫ s, (changedCount n V s : ℝ) ∂sampleMeasure H := by
  have : IsFiniteMeasure (shiftMeasure H) := ⟨by rw [shiftMeasure_univ hH]; simp⟩
  have : IsFiniteMeasure (sampleMeasure H) := inferInstanceAs
    (IsFiniteMeasure ((shiftMeasure H).prod (volume : Measure 𝕋)))
  have hrate (v : ℕ) : (sampleMeasure H).real (rawChange n v) =
      ∫ h, changeMass (blocked (n+1) v) (h:𝕋) ∂shiftMeasure H := by
    rw [sample_mass_integral (rawChange_meas ..)]
    simp_rw [rawChange_slice, changeMass]
  have hInt (v : ℕ) :
      Integrable (fun h : ℝ => changeMass (blocked (n+1) v) (h:𝕋)) (shiftMeasure H) := by
    simpa only [rawChange_slice, changeMass] using sample_mass_integrable hH (rawChange_meas n v)
  have hVn : V.card = n := by have := hV.2; omega
  have h := sum_le_sum (s := V) fun v hv => rawChange_loss (n := n) (V := V) (v := v) hH
  simp_rw [hrate] at h
  rw [← integral_finsetSum V (fun v _ => hInt v), sum_add_distrib, ← mul_sum] at h
  have hd : (∑ v ∈ V, volume.real (dropSet n V v)) =
      ∑ v ∈ V, (2/(n+1:ℝ)-volume.real (retained n V v)) :=
    sum_congr rfl fun v hv => dropSet_mass hn (hV.1 v hv)
  rw [hd] at h
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hVn] at h
  change _ ≤ ∫ s, ((V.filter fun v => s ∈ surviving n V v).card : ℝ) ∂sampleMeasure H
  rw [integral_count_indicator (μ := sampleMeasure H) V (surviving n V) (fun v _ => surviving_meas n V v)]
  change (∫ h, ∑ v ∈ V, changeMass (blocked (n+1) v) (h:𝕋) ∂shiftMeasure H) - _ ≤ _
  have he : (n:ℝ)*(2/(n+1:ℝ)) = 2*n/(n+1:ℝ) := by ring
  rw [he] at h
  linarith only [h]

theorem surviving_pair_count_eq {n : ℕ} {V : Speeds} (s : ShiftSample) :
    (changedCount n V s : ℝ) * ((changedCount n V s : ℝ)-1) =
      ((V.offDiag.filter fun p =>
        s ∈ surviving n V p.1 ∩ surviving n V p.2).card : ℝ) := by
  let A := V.filter fun v => s ∈ surviving n V v
  have h : A.offDiag = V.offDiag.filter (fun p => s ∈ surviving n V p.1 ∩ surviving n V p.2) := by
    ext p
    simp only [mem_offDiag, mem_filter, Set.mem_inter_iff, A]
    tauto
  rw [← h, offDiag_card, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul]
  change (A.card:ℝ) * ((A.card:ℝ)-1) = (A.card:ℝ)*(A.card:ℝ)-(A.card:ℝ)
  ring

theorem surviving_pair_count_sum {n : ℕ} {V : Speeds} (s : ShiftSample) :
    (changedCount n V s : ℝ) * ((changedCount n V s : ℝ)-1) =
      ∑ p ∈ V.offDiag, (surviving n V p.1 ∩ surviving n V p.2).indicator
        (fun _ => (1:ℝ)) s := by
  rw [surviving_pair_count_eq]
  simp only [Set.indicator_apply, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]

theorem integral_surviving_pair_count {n : ℕ} {V : Speeds} {H : ℝ} (hH : 0 ≤ H) :
    (∫ s, (changedCount n V s : ℝ) * ((changedCount n V s : ℝ)-1) ∂sampleMeasure H) =
      ∑ p ∈ V.offDiag, (sampleMeasure H).real (surviving n V p.1 ∩ surviving n V p.2) := by
  have : IsFiniteMeasure (shiftMeasure H) := ⟨by rw [shiftMeasure_univ hH]; simp⟩
  have : IsFiniteMeasure (sampleMeasure H) := inferInstanceAs
    (IsFiniteMeasure ((shiftMeasure H).prod (volume : Measure 𝕋)))
  simp_rw [surviving_pair_count_sum (n := n) (V := V)]
  rw [integral_finsetSum _ (fun p _ => (integrable_const (1:ℝ)).indicator
    ((surviving_meas n V p.1).inter (surviving_meas n V p.2)))]
  exact sum_congr rfl fun p _ => integral_indicator_one
    ((surviving_meas n V p.1).inter (surviving_meas n V p.2))

theorem one_change_mass_lower {n : ℕ} {V : Speeds} {H : ℝ} (hH : 0 ≤ H) :
    (∫ s, (changedCount n V s : ℝ) ∂sampleMeasure H) -
      (∑ p ∈ V.offDiag, (sampleMeasure H).real (surviving n V p.1 ∩ surviving n V p.2)) ≤
      (sampleMeasure H).real {s | changedCount n V s = 1} := by
  have : IsFiniteMeasure (shiftMeasure H) := ⟨by rw [shiftMeasure_univ hH]; simp⟩
  have : IsFiniteMeasure (sampleMeasure H) := inferInstanceAs
    (IsFiniteMeasure ((shiftMeasure H).prod (volume : Measure 𝕋)))
  have hJ : Integrable (fun s => (changedCount n V s : ℝ)) (sampleMeasure H) := by
    simp_rw [changedCount, card_filter_eq_sum_indicator]
    exact integrable_finsetSum _ fun v _ => (integrable_const _).indicator (surviving_meas ..)
  have hJ₂ : Integrable (fun s => (changedCount n V s : ℝ)*((changedCount n V s : ℝ)-1))
      (sampleMeasure H) := by
    simp_rw [surviving_pair_count_sum (n := n) (V := V)]
    exact integrable_finsetSum _ fun _ _ => (integrable_const _).indicator
      ((surviving_meas ..).inter (surviving_meas ..))
  have hm' : MeasurableSet {s | changedCount n V s = 1} := by
    have he : {s | changedCount n V s = 1} = {s | (changedCount n V s:ℝ) = 1} := by
      ext; simp only [Set.mem_ofPred_eq]; norm_cast
    rw [he]
    apply MeasurableSet.preimage (measurableSet_singleton (1:ℝ))
    simp_rw [changedCount, card_filter_eq_sum_indicator]
    exact Finset.measurable_sum _ fun v _ => measurable_const.indicator (surviving_meas ..)
  rw [← integral_surviving_pair_count hH, ← integral_sub hJ hJ₂, ← integral_indicator_one hm']
  apply integral_mono (hJ.sub hJ₂) ((integrable_const _).indicator hm')
  intro s
  change _ ≤ {s | changedCount n V s = 1}.indicator 1 s
  let k := changedCount n V s
  change (k:ℝ) - (k:ℝ)*((k:ℝ)-1) ≤ _ 
  by_cases hk : k = 1
  · rw [Set.indicator_of_mem (show s ∈ {s | changedCount n V s = 1} from hk), hk]
    norm_num
  · rw [Set.indicator_of_notMem (show s ∉ {s | changedCount n V s = 1} from hk)]
    by_cases hz : k = 0
    · simp [hz]
    · have h2 : (2:ℝ) ≤ k := by exact_mod_cast (show 2 ≤ k by omega)
      nlinarith only [mul_nonneg (sub_nonneg.mpr h2) (Nat.cast_nonneg (α := ℝ) k)]

end Height.Work6
