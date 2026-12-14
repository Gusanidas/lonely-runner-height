module

public import Height.Task6.FirstRound
public import Height.Task6.AverageProfile

/-! The raw blocking-change rate, before deletion, and its first passage to
one half. -/
@[expose] public section
noncomputable section
namespace Height.Work6

open MeasureTheory Finset
open scoped ENNReal symmDiff
local notation "𝕋" => UnitAddCircle

def shiftSet (s : Set 𝕋) (h : 𝕋) : Set 𝕋 := (fun t => t+h) ⁻¹' s

def changeSet (s : Set 𝕋) (h : 𝕋) : Set 𝕋 := s ∆ shiftSet s h

def changeMass (s : Set 𝕋) (h : 𝕋) : ℝ := volume.real (changeSet s h)

theorem unit_volume : (volume : Measure 𝕋) Set.univ = 1 := by simp

theorem shiftSet_meas {s : Set 𝕋} (hs : MeasurableSet s) (h : 𝕋) :
    MeasurableSet (shiftSet s h) := hs.preimage (by fun_prop)

theorem changeSet_meas {s : Set 𝕋} (hs : MeasurableSet s) (h : 𝕋) :
    MeasurableSet (changeSet s h) :=
  (hs.diff (shiftSet_meas hs h)).union ((shiftSet_meas hs h).diff hs)

theorem shiftSet_mass {s : Set 𝕋} (hs : MeasurableSet s) (h : 𝕋) :
    volume.real (shiftSet s h) = volume.real s :=
  (measurePreserving_add_right volume h).measureReal_preimage hs.nullMeasurableSet

theorem shiftSet_add (s : Set 𝕋) (h k : 𝕋) :
    shiftSet s (h+k) = shiftSet (shiftSet s h) k := by
  ext t
  simp [shiftSet, add_assoc, add_comm h k]

theorem changeMass_subadd {s : Set 𝕋} (hs : MeasurableSet s) (h k : 𝕋) :
    changeMass s (h+k) ≤ changeMass s h + changeMass s k := by
  have ht : shiftSet s h ∆ shiftSet s (h+k) = shiftSet (changeSet s k) h := by
    rw [add_comm h k, shiftSet_add]
    rfl
  have hh := measureReal_symmDiff_le (μ := (volume : Measure 𝕋))
    (s := s) (t := shiftSet s h) (shiftSet s (h+k)) (measure_ne_top _ _) (measure_ne_top _ _)
  rwa [ht, shiftSet_mass (changeSet_meas hs k)] at hh

theorem changeMass_even {s : Set 𝕋} (hs : MeasurableSet s) (h : 𝕋) :
    changeMass s (-h) = changeMass s h := by
  have he : shiftSet (changeSet s (-h)) h = changeSet s h := by
    ext t
    simp [changeSet, shiftSet, symmDiff_def, add_assoc, or_comm]
  rw [changeMass, changeMass, ← he, shiftSet_mass (changeSet_meas hs _)]

theorem changeMass_zero (s : Set 𝕋) : changeMass s 0 = 0 := by
  simp [changeMass, changeSet, shiftSet]

theorem change_mass_le_of_boundary {s : Set 𝕋} {F : Finset 𝕋}
    (hf : frontier s ⊆ (F : Set 𝕋)) (h : 𝕋) :
    changeMass s h ≤ (F.card : ℝ) * (2*‖h‖) := by
  classical
  have hsub : changeSet s h ⊆ ⋃ a ∈ F, Metric.closedBall a ‖h‖ := by
    intro t ht
    have he : ¬ (t ∈ s ↔ t+h ∈ s) := by
      simp only [changeSet, shiftSet, symmDiff_def, Set.mem_union, Set.mem_sdiff,
        Set.mem_preimage] at ht
      tauto
    obtain ⟨y, hy, hdist⟩ := Work2.crosses he
    exact Set.mem_iUnion₂.mpr ⟨y, hf hy, hdist⟩
  calc
    _ ≤ volume.real (⋃ a ∈ F, Metric.closedBall a ‖h‖) :=
      measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ a ∈ F, volume.real (Metric.closedBall a ‖h‖) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _a ∈ F, 2*‖h‖ := sum_le_sum fun a _ => Work2.ball_bound a (norm_nonneg _)
    _ = _ := by simp

theorem change_mass_continuous {s : Set 𝕋} (hs : MeasurableSet s)
    {F : Finset 𝕋} (hf : frontier s ⊆ (F : Set 𝕋)) :
    Continuous (changeMass s) := by
  apply (show LipschitzWith (2 * (F.card : NNReal)) (changeMass s) from ?_).continuous
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have h1 := changeMass_subadd hs y (x-y)
  have h2 := changeMass_subadd hs x (y-x)
  rw [show y+(x-y) = x by abel] at h1
  rw [show x+(y-x) = y by abel, ← neg_sub, changeMass_even hs] at h2
  have hb := change_mass_le_of_boundary hf (x-y)
  rw [Real.dist_eq, abs_le, dist_eq_norm]
  push_cast
  constructor <;> linarith only [h1, h2, hb]

theorem change_mass_blocked_continuous (N v : ℕ) :
    Continuous (changeMass (blocked N v)) := by
  by_cases hv : v = 0
  · subst v
    have h : blocked N 0 = Set.univ := by
      have hr : 0 ≤ radius N := by unfold radius; positivity
      ext; simp [blocked, hr]
    have he : changeMass (Set.univ : Set 𝕋) = fun _ => 0 := by
      funext t
      simp [changeMass, changeSet, shiftSet]
    rw [h, he]
    exact continuous_const
  let s : Set 𝕋 := {t | ‖t‖ ≤ radius N}
  have hs : MeasurableSet s := (isClosed_le continuous_norm continuous_const).measurableSet
  let ends : Finset 𝕋 := {(radius N : 𝕋), ((-radius N : ℝ) : 𝕋)}
  have hb : frontier s ⊆ ↑ends := fun _ hx =>
    norm_eq_mem_ends (frontier_le_subset_eq continuous_norm continuous_const hx)
  have hPre (h : 𝕋) : changeSet (blocked N v) h =
      (fun t : 𝕋 => (v:ℤ) • t) ⁻¹' changeSet s (v • h) := by
    ext t
    simp [changeSet, shiftSet, symmDiff_def, blocked, s, smul_add]
  have hm := Measure.measurePreserving_zsmul (volume : Measure 𝕋)
    (by exact_mod_cast hv : (v:ℤ) ≠ 0)
  have he (h : 𝕋) : changeMass (blocked N v) h = changeMass s (v • h) := by
    rw [changeMass, changeMass, hPre,
      hm.measureReal_preimage (changeSet_meas hs _).nullMeasurableSet]
  rw [show changeMass (blocked N v) = _ from funext he]
  exact (change_mass_continuous hs hb).comp (by fun_prop)

theorem change_mass_mean {s : Set 𝕋} (hs : MeasurableSet s) :
    (∫ h, changeMass s h) = 2 * volume.real s * (1 - volume.real s) := by
  let A : Set (𝕋 × 𝕋) := {p | p.2 ∈ changeSet s p.1}
  have hA : MeasurableSet A := by
    have h1 := hs.preimage (measurable_snd : Measurable (fun p : 𝕋 × 𝕋 => p.2))
    have h2 := hs.preimage (by fun_prop : Measurable (fun p : 𝕋 × 𝕋 => p.2+p.1))
    exact (h1.diff h2).union (h2.diff h1)
  have hslice (x : 𝕋) : Prod.mk x ⁻¹' A = changeSet s x := rfl
  calc
    _ = ((volume : Measure 𝕋).prod volume).real A := by
      rw [measureReal_def, Measure.prod_apply hA]
      have hm : Measurable (fun x : 𝕋 => volume (Prod.mk x ⁻¹' A)) :=
        measurable_measure_prodMk_left hA
      rw [← integral_toReal hm.aemeasurable
        (Filter.Eventually.of_forall fun _ => measure_lt_top _ _)]
      simp only [hslice, changeMass, measureReal_def]
    _ = 2 * volume.real s * (1-volume.real s) := by
      let D := s ×ˢ sᶜ ∪ sᶜ ×ˢ s
      have hD : MeasurableSet D := (hs.prod hs.compl).union (hs.compl.prod hs)
      have hh : A = (fun p : 𝕋 × 𝕋 => (p.2, p.1+p.2)) ⁻¹' D := by
        ext p
        simp [A, D, changeSet, shiftSet, symmDiff_def, add_comm p.1 p.2, and_comm]
      have hmp := measurePreserving_prod_add_swap_right (volume : Measure 𝕋) volume
      rw [hh, hmp.measureReal_preimage hD.nullMeasurableSet]
      unfold D
      rw [measureReal_union (by
        refine Set.disjoint_left.mpr ?_
        intro _ h1 h2
        exact h2.1 h1.1) (hs.compl.prod hs), measureReal_prod_prod, measureReal_prod_prod,
        measureReal_compl hs]
      simp [measureReal_def]
      ring

def changeRate (n : ℕ) (V : Speeds) (h : 𝕋) : ℝ :=
  ∑ v ∈ V, changeMass (blocked (n+1) v) h

theorem changeRate_first_time {n : ℕ} {V : Speeds} (hn : 2^32 ≤ n) (hV : Valid (n+1) V) :
    ∃ H : ℝ, 0 < H ∧ changeRate n V (H:𝕋) = 1/2 ∧
      (∀ u ∈ Set.Icc (-H) H, changeRate n V (u:𝕋) ≤ 1/2) ∧
      1/4 ≤ intervalAverage (fun h : ℝ => changeRate n V (h:𝕋)) H 0 := by
  have hn2 : 2 ≤ n+1 := by omega
  have hnR : (4294967296 : ℝ) ≤ n := by exact_mod_cast hn
  let w : ℝ := 2/(n+1:ℝ)
  have hvc : V.card = n := by have := hV.2; omega
  have hr : Continuous (changeRate n V) := by
    exact continuous_finsetSum _ fun v _ => change_mass_blocked_continuous _ _
  have hInt : (∫ h, changeRate n V h) = n * (2*w*(1-w)) := by
    unfold changeRate
    rw [integral_finsetSum _ (fun v _ => (change_mass_blocked_continuous _ v).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
    simp_rw [fun v => change_mass_mean (measurable_blocked (n+1) v)]
    have hv (v : ℕ) (hv : v ∈ V) :
        volume.real (blocked (n+1) v) = w := by simpa [w] using blocked_mass hn2 (hV.1 v hv)
    rw [sum_congr rfl (fun v hvV => by rw [hv v hvV])]
    simp [hvc]
  have hbig : (1:ℝ)/2 < (n:ℝ) * (2*w*(1-w)) := by
    have hw1 : (1:ℝ)/n ≤ w := by
      dsimp [w]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hw2 : w ≤ 1/4 := by
      dsimp [w]
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hh : (1:ℝ) ≤ (n:ℝ)*w := by
      rw [← div_le_iff₀' (by positivity)]
      exact hw1
    nlinarith only [hh, hw2, mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hw2)]
  have hhit : ∃ h : 𝕋, 1/2 < changeRate n V h := by
    by_contra! hc
    have hle := integral_mono (μ := (volume : Measure 𝕋)) (hr.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const (1/2:ℝ)) hc
    rw [hInt] at hle
    simp [integral_const, measureReal_def] at hle
    linarith
  obtain ⟨t, ht⟩ := hhit
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective t
  have hz : changeRate n V ((0:ℝ):𝕋) = 0 := by simp [changeRate, changeMass_zero]
  have heven : Function.Even (fun y : ℝ => changeRate n V (y:𝕋)) := by
    intro y
    simp [changeRate, changeMass_even, measurable_blocked]
  have hy : 0 < |y| := by
    by_contra! hh
    have he : y = 0 := abs_eq_zero.mp (le_antisymm hh (abs_nonneg _))
    rw [he, hz] at ht
    norm_num at ht
  have hy' : 1/2 ≤ changeRate n V ((|y|:ℝ):𝕋) := by
    rcases le_total 0 y with h | h
    · simpa [abs_of_nonneg h] using ht.le
    · rw [abs_of_nonpos h, show changeRate n V ((-y:ℝ):𝕋) = _ from heven y]; exact ht.le
  apply first_threshold (hr.comp (AddCircle.continuous_mk' 1)) hz heven _ hy hy'
  intro s t
  change changeRate n V ((s+t:ℝ):𝕋) ≤ changeRate n V (s:𝕋) + changeRate n V (t:𝕋)
  rw [AddCircle.coe_add, changeRate, changeRate, changeRate, ← sum_add_distrib]
  exact sum_le_sum fun v _ => changeMass_subadd (measurable_blocked _ _) _ _

end Height.Work6
