module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Tactic.NormNum

@[expose] public section

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

namespace LonelyRunner

noncomputable def distZ (x : ℝ) : ℝ := |x - (round x : ℝ)|

theorem distZ_eq_iInf (x : ℝ) : distZ x = ⨅ k : ℤ, |x - (k : ℝ)| := by
  apply le_antisymm
  · exact le_ciInf fun k => round_le x k
  · apply ciInf_le _ (round x)
    exact ⟨0, by rintro _ ⟨k, rfl⟩; exact abs_nonneg _⟩

theorem distZ_eq_norm (x : ℝ) : distZ x = ‖(x : UnitAddCircle)‖ := by
  simp [distZ, AddCircle.norm_eq]

theorem continuous_distZ : Continuous distZ := by
  rw [funext distZ_eq_norm]
  exact (AddCircle.continuous_mk' (1 : ℝ)).norm

def uncovered (V : Finset ℕ) (d : ℝ) : Set ℝ :=
  {t ∈ Icc 0 1 | ∀ v ∈ V, d < distZ (v * t)}

def safeCircle (V : Finset ℕ) (d : ℝ) : Set UnitAddCircle :=
  {t | ∀ v ∈ V, d < ‖v • t‖}

theorem measurableSet_safeCircle (V : Finset ℕ) (d : ℝ) :
    MeasurableSet (safeCircle V d) := by
  simp only [safeCircle, ofPred_forall]
  exact MeasurableSet.iInter fun v => MeasurableSet.iInter fun _ =>
    (isOpen_lt continuous_const (continuous_id.nsmul v).norm).measurableSet

theorem volume_uncovered (V : Finset ℕ) (d : ℝ) :
    volume (uncovered V d) = volume (safeCircle V d) := by
  rw [AddCircle.add_projection_respects_measure 1 0 (measurableSet_safeCircle V d)]
  apply measure_congr
  filter_upwards [Ioc_ae_eq_Icc (μ := (volume : Measure ℝ)) (a := 0) (b := 1)] with t ht
  simp only [uncovered, safeCircle, mem_ofPred_eq, mem_inter_iff, mem_preimage, zero_add]
  rw [and_comm]
  simp only [distZ_eq_norm, ← nsmul_eq_mul, AddCircle.coe_nsmul]
  rw [← ht]

def badArc (v : ℕ) (d : ℝ) : Set UnitAddCircle := {t | ‖v • t‖ ≤ d}

theorem measurableSet_badArc (v : ℕ) (d : ℝ) : MeasurableSet (badArc v d) :=
  (isClosed_le (continuous_id.nsmul v).norm continuous_const).measurableSet

theorem preserving_mul {v : ℕ} (hv : 0 < v) :
    MeasurePreserving (fun t : UnitAddCircle => v • t) volume volume := by
  simpa only [natCast_zsmul] using
    (measurePreserving_zsmul (volume : Measure UnitAddCircle) (Int.natCast_ne_zero.mpr hv.ne'))

theorem volume_badArc {v : ℕ} (hv : 0 < v) (d : ℝ) :
    volume (badArc v d) = ENNReal.ofReal (min 1 (2 * d)) := by
  have he : badArc v d = (fun t : UnitAddCircle => v • t) ⁻¹' Metric.closedBall 0 d := by
    ext x; simp [badArc, Metric.mem_closedBall]
  rw [he, (preserving_mul hv).measure_preimage Metric.isClosed_closedBall.measurableSet.nullMeasurableSet,
    AddCircle.volume_closedBall]

end LonelyRunner
