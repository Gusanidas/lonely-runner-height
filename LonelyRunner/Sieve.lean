module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace LonelyRunner

/-- The factorial combination in R3, section 3, evaluated at an integer. -/
def chebyshevStep (n : ℕ) : ℤ :=
  (n : ℤ) - ↑(n / 2) - ↑(n / 3) - ↑(n / 5) - ↑(n / 7)
    + ↑(n / 10) + ↑(n / 14) + ↑(n / 30) - ↑(n / 42) - ↑(n / 210)

theorem chebyshevStep_period (n : ℕ) : chebyshevStep (n + 210) = chebyshevStep n := by
  unfold chebyshevStep
  omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem chebyshevStep_residues :
    ∀ j : Fin 210, (if 1 ≤ j.val ∧ j.val < 6 then (1 : ℤ) else 0) ≤ chebyshevStep j.val := by
  decide

theorem chebyshevStep_lower (n : ℕ) :
    (if 1 ≤ n ∧ n < 6 then (1 : ℤ) else 0) ≤ chebyshevStep n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n < 210
    · exact chebyshevStep_residues ⟨n, hn⟩
    · let m := n - 210
      have hm : m + 210 = n := by dsimp [m]; omega
      have prev := ih m (by dsimp [m]; omega)
      have hp : chebyshevStep n = chebyshevStep m := hm ▸ chebyshevStep_period m
      simp only [hp, show ¬(1 ≤ n ∧ n < 6) by omega, ite_false]
      split at prev <;> omega

/-- The linear coefficient of the balanced ten-factorial combination. -/
noncomputable def chebyshevSlope : ℝ :=
  Real.log 2/2 + Real.log 3/3 + Real.log 5/5 + Real.log 7/7 - Real.log 10/10 -
    Real.log 14/14 - Real.log 30/30 + Real.log 42/42 + Real.log 210/210

theorem chebyshevSlope_bound : (6/5:ℝ) * chebyshevSlope < 1074/1000 := by
  have h8 : 2/15 ≤ Real.log ((8:ℝ)/7) := by
    have h := Real.sum_range_le_log_div (x := (1:ℝ)/15) (by norm_num) (by norm_num) 1
    norm_num at h
    linarith
  rw [Real.log_div (by norm_num) (by norm_num), show (8:ℝ) = 2^3 by norm_num, Real.log_pow] at h8
  unfold chebyshevSlope
  rw [show (210:ℝ) = 5*42 by norm_num, show (42:ℝ) = 3*14 by norm_num,
      show (30:ℝ) = 3*10 by norm_num, show (14:ℝ) = 2*7 by norm_num, show (10:ℝ) = 2*5 by norm_num]
  simp only [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num : (5:ℝ) ≠ 0),
    Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num : (7:ℝ) ≠ 0),
    Real.log_mul (by norm_num : (3:ℝ) ≠ 0) (by norm_num : (2:ℝ)*5 ≠ 0),
    Real.log_mul (by norm_num : (3:ℝ) ≠ 0) (by norm_num : (2:ℝ)*7 ≠ 0),
    Real.log_mul (by norm_num : (5:ℝ) ≠ 0) (by norm_num : (3:ℝ)*(2*7) ≠ 0)]
  linarith only [h8, Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]

end LonelyRunner
