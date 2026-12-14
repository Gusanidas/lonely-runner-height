module

public import LonelyRunner.PackingRows
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace LonelyRunner

private def lowerLog : ℚ := 6931471803/10^10
private def upperTau (e : ℕ) : ℚ :=
  max ((1024/1000)/((e:ℚ)*lowerLog)+1/(2:ℚ)^e)
    (1/(((e:ℚ)-2)*lowerLog+1/2)+1/(((e:ℚ)-2)*lowerLog+1/2)^2)

private theorem tau_checked {e : ℕ} (he : 2 ≤ e) : packingTau e ≤ (upperTau e:ℝ) := by
  have H : (lowerLog:ℝ) ≤ Real.log 2 := by norm_num [lowerLog]; linarith [Real.log_two_gt_d9]
  have hpos : (0:ℝ) < lowerLog := by norm_num [lowerLog]
  have he' : (2:ℝ) ≤ e := by exact_mod_cast he
  have hbase : 0 < ((e:ℝ)-2)*(lowerLog:ℝ)+1/2 := by nlinarith only [mul_nonneg (sub_nonneg.mpr he') hpos.le]
  have hh := add_le_add_left (mul_le_mul_of_nonneg_left H (sub_nonneg.mpr he')) (1/2:ℝ)
  simp only [upperTau,packingTau,Rat.cast_max,Rat.cast_add,Rat.cast_div,Rat.cast_pow,Rat.cast_one,Rat.cast_mul,Rat.cast_sub,Rat.cast_ofNat,Rat.cast_natCast]
  apply max_le_max
  · apply add_le_add_left
    exact div_le_div_of_nonneg_left (by norm_num) (mul_pos (by linarith) hpos) (mul_le_mul_of_nonneg_left H (Nat.cast_nonneg _))
  · exact add_le_add (one_div_le_one_div_of_le hbase hh)
      (one_div_le_one_div_of_le (sq_pos_of_pos hbase) (pow_le_pow_left₀ hbase.le hh 2))

private theorem check_e {e : ℕ} (he : 2 ≤ e) {a b : ℚ}
    (hA : max (1/(1270:ℚ)) (upperTau e+1/(2:ℚ)^(e/2)) ≤ a)
    (hB : 2/(2:ℚ)^(e/2)+(upperTau e+1/1270)^2 ≤ b) :
    axisDensity e ≤ (a:ℝ) ∧ interiorDensity e ≤ (b:ℝ) := by
  have H := tau_checked he
  have hτ : 0 ≤ packingTau e := (show 0 ≤ (1024/1000:ℝ)/((e:ℝ)*Real.log 2)+1/2^e by positivity).trans (le_max_left _ _)
  have hA' := (Rat.cast_le (K := ℝ)).mpr hA; have hB' := (Rat.cast_le (K := ℝ)).mpr hB
  simp only [Rat.cast_max,Rat.cast_one,Rat.cast_add,Rat.cast_div,Rat.cast_ofNat,Rat.cast_pow] at hA' hB'
  exact ⟨(max_le_max le_rfl (add_le_add_left H _)).trans hA',
    (add_le_add_right (pow_le_pow_left₀ (by positivity : 0 ≤ packingTau e+1/1270) (add_le_add_left H _) 2) _).trans hB'⟩

theorem axis_interior_87 : axisDensity 87 ≤ 171133064/10^10 ∧ interiorDensity 87 ≤ 3204354/10^10 := by
  have H := check_e (e := 87) (a := 171133064/10^10) (b := 3204354/10^10) (by decide) (by decide +kernel) (by decide +kernel)
  simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_pow] using H

theorem axis_interior_53 : axisDensity 53 ≤ 286716773/10^10 ∧ interiorDensity 53 ≤ 8678663/10^10 := by
  have H := check_e (e := 53) (a := 286716773/10^10) (b := 8678663/10^10) (by decide) (by decide +kernel) (by decide +kernel)
  simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_pow] using H

end LonelyRunner
