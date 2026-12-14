module

public import Height.Round2
import Height.Task2.Kernel
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Integrate a count of finitely many translates against the torus probability
measure. The translations are indexed with multiplicity. -/

public section
noncomputable section
namespace Height.Work5

open MeasureTheory Finset
open scoped Classical Height.Work2

theorem average_translates {d : ℕ} {ι : Type*} [Fintype ι] (shift : ι → Torus d)
    {S : Set (Torus d)} (hS : MeasurableSet S) {c : ℝ}
    (h : ∀ x, c ≤ ((univ.filter fun w => x + shift w ∈ S).card : ℝ)) :
    c ≤ (Fintype.card ι : ℝ) * volume.real S := by
  let B (w : ι) := (fun x => x + shift w) ⁻¹' S
  have hB (w : ι) : MeasurableSet (B w) := hS.preimage (by fun_prop)
  let I (w : ι) : Torus d → ℝ := (B w).indicator 1
  have hI (w : ι) : Integrable (I w) := (integrable_const (1 : ℝ)).indicator (hB w)
  have hcount (x : Torus d) :
      ((univ.filter fun w => x + shift w ∈ S).card : ℝ) = ∑ w, I w x := by
    rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
    simp [I, B, Set.indicator_apply]
  have hmass (w : ι) : (∫ x, I w x) = volume.real S := by
    rw [integral_indicator_one (hB w)]
    exact (measurePreserving_add_right volume (shift w)).measureReal_preimage hS.nullMeasurableSet
  calc
    c = ∫ _x : Torus d, c := by rw [integral_const, probReal_univ, one_smul]
    _ ≤ ∫ x : Torus d, ∑ w, I w x :=
      integral_mono (integrable_const _) (integrable_finsetSum _ fun w _ => hI w)
        (fun x => (h x).trans_eq (hcount x))
    _ = ∑ w, ∫ x, I w x := integral_finsetSum _ fun w _ => hI w
    _ = (Fintype.card ι : ℝ) * volume.real S := by simp [hmass]

end Height.Work5
