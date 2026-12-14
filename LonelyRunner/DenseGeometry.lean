module

public import LonelyRunner.DenseTable
public import Mathlib.Algebra.Ring.Periodic

@[expose] public section

open Set MeasureTheory

namespace LonelyRunner

noncomputable def denseDeviation := mixtureDeviation Finset.univ denseTable.W denseTable.A denseTable.B
noncomputable def denseSlope := mixtureSlope Finset.univ denseTable.W denseTable.A denseTable.B

private theorem base_one (i : denseTable.Id) : denseTable.A i=1 := by
  have H : ∀ i : denseTable.Id, denseTable.base (denseTable.row i)=1 := by decide +kernel
  unfold RadiusTable.A; exact_mod_cast H i

private theorem top_sixty (i : denseTable.Id) : denseTable.B i*60=(denseTable.row i).upper := by
  unfold RadiusTable.B RadiusTable.top
  push_cast; change _ / (60:ℝ)*60 = _; ring

private theorem slope_period : Function.Periodic denseSlope 60 := by
  intro t; unfold denseSlope mixtureSlope; apply Finset.sum_congr rfl; intro i _
  rw [base_one i,one_mul,one_mul,mul_add,top_sixty,Int.fract_add_natCast]
  rw [show t+60=t+(60:ℕ) by norm_num,Int.fract_add_natCast]

theorem deviation_period : Function.Periodic denseDeviation 60 := by
  intro t; unfold denseDeviation mixtureDeviation; apply Finset.sum_congr rfl; intro i _
  simp only [base_one,one_mul,mul_add,top_sixty,sawtoothVariance,Int.fract_add_natCast]
  rw [show t+60=t+(60:ℕ) by norm_num,Int.fract_add_natCast]

private theorem sawtooth_even (t : ℝ) : sawtoothVariance (-t)=sawtoothVariance t := by
  by_cases h : Int.fract t=0
  · simp [sawtoothVariance,h,Int.fract_neg_eq_zero.mpr h]
  · simp only [sawtoothVariance,Int.fract_neg h]; ring

theorem deviation_even (t : ℝ) : denseDeviation (-t)=denseDeviation t := by
  unfold denseDeviation mixtureDeviation; simp only [mul_neg,sawtooth_even]

private def halfCap : ℚ := 1194600/(2*10^6)
private def slopeValue (n d : ℕ) : ℚ :=
  (denseTable.floorSum n d:ℚ)/(denseTable.weightDen*denseTable.lowerDen)-denseTable.mean*((n:ℚ)/d)

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem knot_cap : ∀ i : denseTable.Id, ∀ k : Fin ((denseTable.row i).upper+1),
    slopeValue (k.val*60) (denseTable.row i).upper ≤ halfCap := by decide +kernel

/-- R3's absolute height slope on an entire period and all its translates. -/
theorem dense_height_slope (t : ℝ) : denseSlope t ≤ 1194600/(2*10^6) := by
  let k := ⌊t/60⌋
  let y := t-(k:ℝ)*60
  have hy : y ∈ Icc 0 60 := by
    have H := Int.floor_le (t/60); have J := Int.lt_floor_add_one (t/60)
    change 0 ≤ t-((⌊t/60⌋:ℤ):ℝ)*60 ∧ _; dsimp [y,k]; constructor <;> linarith
  rw [← slope_period.sub_int_mul_eq (x := t) k]
  have hA (i : denseTable.Id) (_ : i ∈ (Finset.univ:Finset denseTable.Id)) : 0 < denseTable.A i := by rw [base_one]; norm_num
  have hAB (i : denseTable.Id) (_ : i ∈ (Finset.univ:Finset denseTable.Id)) := RadiusTable.base_le_top denseTable_valid i
  apply monotone_bound_of_knots Finset.univ denseTable.W denseTable.A denseTable.B (fun i _ => denseTable.weight_nonneg i)
    hA hAB (by norm_num : (0:ℝ) ≤ 0) (fun _ => 1194600/(2*10^6)) (fun _ _ _ => le_rfl) _ _ hy
  · norm_num [mixtureSlope]
  · intro i _ j hj
    have hB := (hA i (Finset.mem_univ _)).trans_le (hAB i (Finset.mem_univ _))
    have hvid := (div_le_iff₀ hB).mp hj.2
    rw [mul_comm (60:ℝ),top_sixty] at hvid
    have hj' : j < (denseTable.row i).upper+1 := Nat.lt_succ_of_le (by exact_mod_cast hvid)
    have H := knot_cap i ⟨j,hj'⟩
    change slopeValue (j*60) (denseTable.row i).upper ≤ halfCap at H
    have hrep : (j:ℝ)/denseTable.B i = ((j*60:ℕ):ℝ)/(denseTable.row i).upper := by
      rw [← top_sixty,Nat.cast_mul,Nat.cast_ofNat]; field_simp
    rw [hrep, RadiusTable.slope_at_fraction denseTable denseTable_valid]
    simpa only [slopeValue,halfCap,Rat.cast_div,Rat.cast_sub,Rat.cast_mul,Rat.cast_natCast,Rat.cast_ofNat,Rat.cast_pow] using (Rat.cast_le (K := ℝ)).mpr H

private theorem deviation_oriented {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    denseDeviation v-denseDeviation u ≤ (1194600/10^6)*(v-u) := by
  have hA (i : denseTable.Id) (_ : i ∈ (Finset.univ:Finset denseTable.Id)) : 0 < denseTable.A i := by rw [base_one]; norm_num
  have hB (i : denseTable.Id) (hi : i ∈ (Finset.univ:Finset denseTable.Id)) :=
    (hA i hi).trans_le (RadiusTable.base_le_top denseTable_valid i)
  rw [denseDeviation,mixtureDeviation_sub _ _ _ _ hA hB hu (hu.trans huv)]
  have H := intervalIntegral.integral_mono_on huv (mixtureSlope_integrable _ _ _ _ hA hB u v) (μ := volume)
    (g := fun _ => (1194600/(2*10^6):ℝ)) intervalIntegrable_const (fun t _ => dense_height_slope t)
  simp only [intervalIntegral.integral_const,smul_eq_mul] at H; linarith only [H]

/-- Every pair of arguments on the nonnegative axis obeys the sharp two-sided slope bound. -/
theorem dense_deviation_lipschitz {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    |denseDeviation v-denseDeviation u| ≤ (1194600/10^6)*(v-u) := by
  apply abs_le.mpr; refine ⟨?_,deviation_oriented hu huv⟩
  let k := ⌈v/60⌉₊
  have h := Nat.le_ceil (v/60)
  have Hv : 0 ≤ (k:ℝ)*60-v := by dsimp [k]; linarith
  have HH := deviation_oriented Hv (show (k:ℝ)*60-v ≤ (k:ℝ)*60-u by linarith)
  rw [deviation_period.nat_mul_sub_eq,deviation_period.nat_mul_sub_eq,deviation_even,deviation_even] at HH
  linarith only [HH]

end LonelyRunner
