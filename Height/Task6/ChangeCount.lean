module

public import Height.Task6.ChangeCompare
public import Height.Task6.Overlap

/-! A surviving change is counted once, at its blocked endpoint. -/
@[expose] public section
noncomputable section
namespace Height.Work6

open MeasureTheory Finset
open scoped symmDiff Classical
local notation "𝕋" => UnitAddCircle

abbrev ShiftSample := ℝ × 𝕋

def leftTime (s : ShiftSample) : 𝕋 := s.2
def rightTime (s : ShiftSample) : 𝕋 := s.2+(s.1:𝕋)

theorem leftTime_meas : Measurable leftTime := measurable_snd
theorem rightTime_meas : Measurable rightTime := by unfold rightTime; fun_prop

theorem endpoint_preserving {H : ℝ} (hH : 0 ≤ H) :
    MeasurePreserving leftTime ((shiftMeasure H).prod volume) volume ∧
      MeasurePreserving rightTime ((shiftMeasure H).prod volume) volume := by
  have : IsFiniteMeasure (shiftMeasure H) := ⟨by rw [shiftMeasure_univ hH]; simp⟩
  constructor
  · refine ⟨leftTime_meas, ?_⟩
    ext E hE
    rw [Measure.map_apply leftTime_meas hE,
      Measure.prod_apply (hE.preimage leftTime_meas)]
    have hpre (x : ℝ) : Prod.mk x ⁻¹' (leftTime ⁻¹' E) = E := rfl
    simp_rw [hpre, lintegral_const, shiftMeasure_univ hH, mul_one]
  · refine ⟨rightTime_meas, ?_⟩
    ext E hE
    rw [Measure.map_apply rightTime_meas hE, Measure.prod_apply (hE.preimage rightTime_meas)]
    have he (h : ℝ) : volume (Prod.mk h ⁻¹' (rightTime ⁻¹' E)) = volume E :=
      (measurePreserving_add_right volume ((h:ℝ):𝕋)).measure_preimage hE.nullMeasurableSet
    simp_rw [he, lintegral_const, shiftMeasure_univ hH, mul_one]

def dropSet (n : ℕ) (V : Speeds) (v : ℕ) : Set 𝕋 := blocked (n+1) v \ retained n V v

def surviving (n : ℕ) (V : Speeds) (v : ℕ) : Set ShiftSample :=
  (leftTime ⁻¹' retained n V v \ rightTime ⁻¹' blocked (n+1) v) ∪
    (rightTime ⁻¹' retained n V v \ leftTime ⁻¹' blocked (n+1) v)

theorem surviving_meas (n : ℕ) (V : Speeds) (v : ℕ) :
    MeasurableSet (surviving n V v) :=
  ((measurable_retained ..).preimage leftTime_meas |>.diff
    ((measurable_blocked ..).preimage rightTime_meas)).union
  ((measurable_retained ..).preimage rightTime_meas |>.diff
    ((measurable_blocked ..).preimage leftTime_meas))

def noDrops (n : ℕ) (V : Speeds) (s : ShiftSample) : Prop :=
  ∀ v ∈ V, leftTime s ∉ dropSet n V v ∧ rightTime s ∉ dropSet n V v

def changedCount (n : ℕ) (V : Speeds) (s : ShiftSample) : ℕ :=
  (V.filter fun v => s ∈ surviving n V v).card

def unusual (n : ℕ) (V : Speeds) : Set 𝕋 :=
  {t | (active n V t).card ≠ 1 ∧ (active n V t).card ≠ 4}

theorem surviving_count_one {n : ℕ} {V : Speeds} {s : ShiftSample}
    (hd : noDrops n V s) (hc : changedCount n V s = 1) :
    leftTime s ∈ unusual n V ∨ rightTime s ∈ unusual n V := by
  let L := active n V (leftTime s)
  let R := active n V (rightTime s)
  have hb (v : ℕ) (hv : v ∈ V) :
      (leftTime s ∈ blocked (n+1) v ↔ leftTime s ∈ retained n V v) ∧
      (rightTime s ∈ blocked (n+1) v ↔ rightTime s ∈ retained n V v) := by
    have he := retained_subset_blocked n V v
    obtain ⟨hl, hr⟩ := hd v hv
    exact ⟨⟨fun hb => not_not.mp (fun hn => hl ⟨hb,hn⟩), fun h => he h⟩,
      ⟨fun hb => not_not.mp (fun hn => hr ⟨hb,hn⟩), fun h => he h⟩⟩
  have hJ : V.filter (fun v => s ∈ surviving n V v) = (L \ R) ∪ (R \ L) := by
    ext v
    by_cases hv : v ∈ V
    · simp only [surviving, Set.mem_union, Set.mem_sdiff, Set.mem_preimage,
        mem_filter, hv, true_and, mem_union, mem_sdiff, L, R, active,
        (hb v hv).1, (hb v hv).2]
    · simp [L, R, active, hv]
  have hdd : Disjoint (L \ R) (R \ L) := by
    refine disjoint_left.mpr fun z hz hw => ?_
    exact (mem_sdiff.mp hz).2 (mem_sdiff.mp hw).1
  have hh : (L \ R).card + (R \ L).card = 1 := by
    rw [← card_union_of_disjoint hdd, ← hJ]
    exact hc
  have h1 := card_sdiff_add_card_eq_card (inter_subset_left : L ∩ R ⊆ L)
  have h2 := card_sdiff_add_card_eq_card (inter_subset_right : L ∩ R ⊆ R)
  have hL : L \ (L ∩ R) = L \ R := by ext; simp
  have hR : R \ (L ∩ R) = R \ L := by ext; simp
  rw [hL] at h1
  rw [hR] at h2
  change (L.card ≠ 1 ∧ L.card ≠ 4) ∨ (R.card ≠ 1 ∧ R.card ≠ 4)
  omega

theorem unusual_meas (n : ℕ) (V : Speeds) : MeasurableSet (unusual n V) := by
  classical
  have he (t : 𝕋) : eventCount n V (V.powersetCard 1) t = ((active n V t).card : ℝ) := by
    rw [eventCount_eq, powersetCard_active, card_powersetCard, Nat.choose_one_right]
  have hmeas : Measurable (eventCount n V (V.powersetCard 1)) :=
    Finset.measurable_sum _ (fun I _ => measurable_const.indicator (measurable_simultaneous ..))
  have h : unusual n V = (eventCount n V (V.powersetCard 1)) ⁻¹' ({(1:ℝ),4}ᶜ) := by
    ext t
    simp [unusual, he, show ((active n V t).card : ℝ) = 1 ↔ (active n V t).card = 1 from by norm_cast,
      show ((active n V t).card : ℝ) = 4 ↔ (active n V t).card = 4 from by norm_cast]
  rw [h]
  exact ((measurableSet_singleton _).insert _).compl.preimage hmeas

theorem dropSet_mass {n v : ℕ} {V : Speeds} (hn : 1 ≤ n) (hv : 0 < v) :
    volume.real (dropSet n V v) = 2/(n+1:ℝ) - volume.real (retained n V v) := by
  rw [dropSet, measureReal_sdiff (μ := (volume : Measure 𝕋)) (retained_subset_blocked n V v)
    (measurable_retained n V v) (measure_ne_top _ _), blocked_mass (by omega) hv]
  norm_cast

theorem sample_deletion_loss {n : ℕ} {V : Speeds} (hn : 1 ≤ n) (hV : Valid (n+1) V)
    {H : ℝ} (hH : 0 ≤ H) :
    ((shiftMeasure H).prod volume).real {s | ¬ noDrops n V s} ≤
      2 * (2*n/(n+1:ℝ) - ∑ v ∈ V, volume.real (retained n V v)) := by
  let μ := (shiftMeasure H).prod (volume : Measure 𝕋)
  have : IsFiniteMeasure (shiftMeasure H) := ⟨by rw [shiftMeasure_univ hH]; simp⟩
  have hμ : IsFiniteMeasure μ := inferInstance
  have he : {s | ¬ noDrops n V s} =
      ⋃ v ∈ V, (leftTime ⁻¹' dropSet n V v) ∪ (rightTime ⁻¹' dropSet n V v) := by
    ext s
    simp only [noDrops, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_union, Set.mem_preimage]
    push Not
    simp only [exists_prop]
    refine exists_congr fun v => and_congr_right fun _ => ?_
    tauto
  have hD (v : ℕ) : MeasurableSet (dropSet n V v) :=
    (measurable_blocked ..).diff (measurable_retained ..)
  have hVn : V.card = n := by have := hV.2; omega
  change μ.real {s | ¬ noDrops n V s} ≤ _
  rw [he]
  calc
    _ ≤ ∑ v ∈ V, μ.real ((leftTime ⁻¹' dropSet n V v) ∪ (rightTime ⁻¹' dropSet n V v)) :=
      measureReal_biUnion_finset_le _ _
    _ ≤ ∑ v ∈ V, 2*(2/(n+1:ℝ)-volume.real (retained n V v)) := by
      apply sum_le_sum
      intro v hv
      refine (measureReal_union_le _ _).trans_eq ?_
      rw [(endpoint_preserving hH).1.measureReal_preimage (hD v).nullMeasurableSet,
        (endpoint_preserving hH).2.measureReal_preimage (hD v).nullMeasurableSet,
        dropSet_mass hn (hV.1 v hv)]
      ring
    _ = _ := by rw [← mul_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, hVn]; ring

theorem unusual_mass_of_single {n : ℕ} {V : Speeds} (hn : 1 ≤ n) (hV : Valid (n+1) V)
    {H : ℝ} (hH : 0 ≤ H) :
    ((shiftMeasure H).prod volume).real {s | changedCount n V s = 1} ≤
      2 * volume.real (unusual n V) +
        2 * (2*n/(n+1:ℝ) - ∑ v ∈ V, volume.real (retained n V v)) := by
  let μ := (shiftMeasure H).prod (volume : Measure 𝕋)
  have : IsFiniteMeasure (shiftMeasure H) := ⟨by rw [shiftMeasure_univ hH]; simp⟩
  have hμ : IsFiniteMeasure μ := inferInstance
  have hsub : {s | changedCount n V s = 1} ⊆
      ((leftTime ⁻¹' unusual n V) ∪ (rightTime ⁻¹' unusual n V)) ∪ {s | ¬ noDrops n V s} := by
    intro s hs
    by_cases hh : noDrops n V s
    · exact Or.inl (surviving_count_one hh hs)
    · exact Or.inr hh
  calc
    _ ≤ μ.real _ := measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ μ.real ((leftTime ⁻¹' unusual n V) ∪ (rightTime ⁻¹' unusual n V)) +
        μ.real {s | ¬ noDrops n V s} := measureReal_union_le _ _
    _ ≤ _ := by
      apply add_le_add _ (sample_deletion_loss hn hV hH)
      refine (measureReal_union_le _ _).trans_eq ?_
      rw [(endpoint_preserving hH).1.measureReal_preimage (unusual_meas ..).nullMeasurableSet,
        (endpoint_preserving hH).2.measureReal_preimage (unusual_meas ..).nullMeasurableSet]
      ring

end Height.Work6
