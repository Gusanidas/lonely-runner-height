module

public import LonelyRunner.SparseCertificate
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

open MeasureTheory Set

namespace LonelyRunner

private theorem floor_monotone : Monotone (fun y : ℝ => (⌊y⌋ : ℝ)) :=
  fun _ _ h => Int.cast_le.mpr (Int.floor_mono h)

/-- The integral of the integer part, with the endpoint correction kept exactly. -/
theorem integral_floor_zero {y : ℝ} (hy : 0 ≤ y) :
    ∫ t in 0..y, (⌊t⌋ : ℝ) = (y^2-y+sawtoothVariance y)/2 := by
  have cell (j : ℕ) {y : ℝ} (hl : (j:ℝ) ≤ y) (hr : y ≤ j+1) :
      (∫ t in (j:ℝ)..y, (⌊t⌋ : ℝ)) = (y-j)*j := by
    calc
      _ = ∫ _t in (j:ℝ)..y, (j:ℝ) := by
        rw [intervalIntegral.integral_of_le hl, intervalIntegral.integral_of_le hl,
          integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
        apply setIntegral_congr_fun measurableSet_Ioo
        intro t ht
        have he : ⌊t⌋ = (j:ℤ) := Int.floor_eq_iff.mpr (by simpa using And.intro ht.1.le (ht.2.trans_le hr))
        simp [he]
      _ = _ := by simp
  have whole (j : ℕ) : (∫ t in (0:ℝ)..(j:ℝ), (⌊t⌋ : ℝ)) = j*((j:ℝ)-1)/2 := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (floor_monotone.intervalIntegrable (μ := volume) (a := 0) (b := j)) floor_monotone.intervalIntegrable,
        ih, cell j (by push_cast; linarith) (by push_cast; rfl)]
      push_cast; ring
  let j := ⌊y⌋₊
  have hj : (j:ℝ) = (⌊y⌋ : ℝ) := by simp [j, ← Int.natCast_floor_eq_floor hy]
  have hl : (j:ℝ) ≤ y := Nat.floor_le hy
  have hr : y ≤ j+1 := (Nat.lt_floor_add_one y).le
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (floor_monotone.intervalIntegrable (μ := volume) (a := 0) (b := j)) floor_monotone.intervalIntegrable,
    whole, cell j hl hr, hj, sawtoothVariance, Int.fract]
  ring

/-- For nonnegative endpoints the integral of the centered fractional part
is an endpoint difference of the periodic quadratic. -/
theorem integral_fract_centered {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (∫ t in a..b, (Int.fract t-1/2)) = (sawtoothVariance a - sawtoothVariance b)/2 := by
  have hfl : (∫ t in a..b, (⌊t⌋ : ℝ)) =
      (b^2-b+sawtoothVariance b)/2 - (a^2-a+sawtoothVariance a)/2 := by
    rw [← integral_floor_zero hb, ← integral_floor_zero ha]
    exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
      floor_monotone.intervalIntegrable floor_monotone.intervalIntegrable)
  have hid : IntervalIntegrable (fun t : ℝ => t) volume a b := continuous_id.intervalIntegrable a b
  have hdiff : IntervalIntegrable (fun t : ℝ => t - (⌊t⌋ : ℝ)) volume a b := hid.sub floor_monotone.intervalIntegrable
  simp only [Int.fract]
  rw [intervalIntegral.integral_sub hdiff (intervalIntegrable_const (c := (1/2:ℝ))),
    intervalIntegral.integral_sub hid floor_monotone.intervalIntegrable, hfl,
    intervalIntegral.integral_const, integral_id]
  simp only [smul_eq_mul]; ring

end LonelyRunner
