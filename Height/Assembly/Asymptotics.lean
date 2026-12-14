module

public import Height.Assembly.Cutoff
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-! Upper bounds for all the rounding in the computable cutoff, and log B(j) = o(j). -/
namespace Height.Checking
open Real Filter Asymptotics

lemma clog_upper {a : ℕ} (ha : 1 < a) : (Nat.clog 2 a:ℝ) ≤ 2 * log a + 1 := by
  have lt := Nat.pow_pred_clog_lt_self 2 ha
  have h : (2:ℝ)^(Nat.clog 2 a).pred ≤ a := by exact_mod_cast lt.le
  have l := log_le_log (by positivity) h
  rw [log_pow] at l
  have e : (Nat.clog 2 a:ℝ) = ((Nat.clog 2 a).pred:ℝ)+1 := by
    exact_mod_cast (Nat.succ_pred_eq_of_pos (Nat.clog_pos (by decide : 1 < 2) ha)).symm
  linarith only [e,l,mul_le_mul_of_nonneg_left Work1.log_half
    (Nat.cast_nonneg (α := ℝ) (Nat.clog 2 a).pred)]

lemma rounded {x : ℝ} (h : 1 ≤ x) : (⌈x⌉₊:ℝ) ≤ 2*x := by
  linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ x)]

lemma dyadic_upper (C : ℚ) {j : ℕ} (hj : 2 ≤ j) :
    log (dyadic C j:ℝ) ≤ 72 * (⌈C⌉₊:ℝ) * phi j := by
  have j2 : 2 ≤ (j:ℝ) := by exact_mod_cast hj
  have log1 := Work1.log_two_mul (s := j) (by linarith)
  have a : (cubeUp (j^2):ℝ) ≤ 2 * (j:ℝ) ^ (2/3:ℝ) := by
    rw [cubeUp_spec]
    push_cast
    exact rounded (one_le_rpow (by linarith) (by norm_num))
  have b : (cubeUp (Nat.clog 2 (2*j)^4):ℝ) ≤ 18 * log (2*(j:ℝ)) ^ (4/3:ℝ) := by
    have c1 : (1:ℝ) ≤ Nat.clog 2 (2*j) := by
      exact_mod_cast (Nat.clog_pos (by decide : 1 < 2) (show 1 < 2*j by omega))
    have c2 : (Nat.clog 2 (2*j):ℝ) ≤ 3 * log (2*(j:ℝ)) := by
      have := clog_upper (a := 2*j) (by omega)
      push_cast at this
      linarith
    have r : (3:ℝ) ^ (4/3:ℝ) ≤ 9 := by
      apply (rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 3)
        (by norm_num : (4/3:ℝ) ≤ 2)).trans
      norm_num
    rw [cubeUp_spec]
    push_cast
    apply (rounded (one_le_rpow c1 (by norm_num : (0:ℝ) ≤ 4/3))).trans
    apply (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) c2
      (by norm_num : (0:ℝ) ≤ 4/3)) (by norm_num : (0:ℝ) ≤ 2)).trans
    rw [Real.mul_rpow (by norm_num) (by linarith),← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg (by linarith) _)
  have h2 : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [dyadic,Nat.cast_pow,log_pow,exponent,phi]
  push_cast
  apply (mul_le_of_le_one_right (by positivity) h2).trans
  apply (mul_le_mul (mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ 2 * (⌈C⌉₊:ℝ)))
    b (by positivity) (by positivity)).trans
  exact le_of_eq (by ring)

theorem phi_sublinear : phi =o[atTop] (fun n : ℕ => (n:ℝ)) := by
  have little := isLittleO_log_rpow_rpow_atTop (4/3) (by norm_num : (0:ℝ) < 1/3)
  have grow : Tendsto (fun n : ℕ => 2 * (n:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  rw [isLittleO_iff]
  intro c hc
  filter_upwards [(little.comp_tendsto grow).def (half_pos hc),eventually_ge_atTop 2] with n h hn
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have lp : 0 ≤ log (2*(n:ℝ)) := log_nonneg (by linarith)
  change ‖log (2*(n:ℝ)) ^ (4/3:ℝ)‖ ≤ c/2 * ‖(2*(n:ℝ)) ^ (1/3:ℝ)‖ at h
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)] at h
  rw [phi,Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity)]
  calc
    _ ≤ (2*(n:ℝ)) ^ (2/3:ℝ) * (c/2 * (2*(n:ℝ)) ^ (1/3:ℝ)) :=
      mul_le_mul (rpow_le_rpow (by positivity) (by linarith) (by norm_num)) h
        (by positivity) (by positivity)
    _ = c/2 * ((2*(n:ℝ)) ^ (2/3:ℝ) * (2*(n:ℝ)) ^ (1/3:ℝ)) := by ring
    _ = _ := by
      rw [← Real.rpow_add (by positivity),show (2/3:ℝ)+1/3=1 by norm_num,rpow_one]
      ring

theorem log_cutoff_bound (C : ℚ) (N₀ : ℕ) :
    (fun j : ℕ => log (cutoff C N₀ j:ℝ)) =O[atTop] phi := by
  rw [isBigO_iff]
  refine ⟨72 * (⌈C⌉₊:ℝ),?_⟩
  filter_upwards [eventually_ge_atTop N₀,eventually_ge_atTop 2] with j h hj
  have hp : 0 < classicalBound j := pow_pos (Nat.choose_pos hj) _
  have hs : 0 < cutoff C N₀ j := by
    rw [cutoff,ite_eq_right (not_lt.mpr h)]
    unfold dyadic
    positivity
  have hm : cutoff C N₀ j ≤ dyadic C j := by
    rw [cutoff,ite_eq_right (not_lt.mpr h)]
    exact min_le_right _ _
  have one : (1:ℝ) ≤ cutoff C N₀ j := by exact_mod_cast hs
  rw [Real.norm_of_nonneg (log_nonneg one),Real.norm_of_nonneg (Work1.phi_positive (by omega)).le]
  exact (log_le_log (by positivity) (Nat.cast_le.mpr hm)).trans (dyadic_upper C hj)

theorem subexponential (C : ℚ) (N₀ : ℕ) :
    (fun j : ℕ => log (cutoff C N₀ j:ℝ)) =o[atTop] (fun j => (j:ℝ)) :=
  (log_cutoff_bound C N₀).trans_isLittleO phi_sublinear

end Height.Checking
