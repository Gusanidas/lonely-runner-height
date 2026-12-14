module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Bounds with symbolic exponents. All logarithms below have base two. -/
public section
namespace Height.Work4

theorem clause_budget {x : ℕ} (hx : 16 ≤ x) :
    x + x * (x+1) * (4*x) ≤ x^4 := by
  have h1 : x ≤ x^3 := Nat.le_self_pow (by decide) _
  have h2 := Nat.mul_le_mul_right (x^2) hx
  have h3 := Nat.mul_le_mul_right (x^3) hx
  nlinarith

private theorem log_bound {x : ℕ} {μ : ℝ} (hp : 0 < μ) (hm : 1 ≤ μ * 2^x)
    {z : ℝ} (hz : 0 < z) {a b : ℕ} (he : a + 6 + x ≤ b)
    (heq : z = 64 * 2^a / μ) : Real.logb 2 z ≤ b := by
  have h2 : (1 : ℝ) < 2 := by norm_num
  calc
    _ ≤ Real.logb 2 ((2 : ℝ)^b) := by
      apply Real.logb_le_logb_of_le h2 hz
      refine le_trans ?_ (pow_le_pow_right₀ h2.le he)
      rw [heq, div_le_iff₀ hp, pow_add, pow_add]
      convert! mul_le_mul_of_nonneg_left hm (show (0 : ℝ) ≤ 64 * 2^a by positivity) using 1 <;> ring
    _ = _ := by rw [Real.logb_pow, Real.logb_self_eq_one h2, mul_one]

theorem degree_budget {x : ℕ} {μ : ℝ} (hx : 16 ≤ x) (hp : 0 < μ) (hm : 1 ≤ μ * 2^x) :
    (136 * max 4 ⌈Real.logb 2 (((↑(2^(x^4) : ℕ) : ℝ) ^ 3) / (μ/32/2))⌉₊ + 3) *
      max 1 ⌊Real.logb 2 (2 * (↑(2^(x^4) : ℕ) : ℝ) / (μ/32))⌋₊ ≤ x^110 := by
  have hx1 : 1 ≤ x := by omega
  have h4 : x + 6 ≤ x^4 := by
    have h2 : x^2 ≤ x^4 := Nat.pow_le_pow_right hx1 (by decide)
    nlinarith
  have hn : (↑(2^(x^4) : ℕ) : ℝ) = 2^(x^4) := by push_cast; rfl
  rw [hn]
  have hceil : max 4 ⌈Real.logb 2 (((2 : ℝ)^(x^4))^3 / (μ/32/2))⌉₊ ≤ 4*x^4 := by
    refine max_le (by omega) (Nat.ceil_le.mpr ?_)
    apply log_bound hp hm (by positivity) (a := x^4 * 3) (by omega)
    rw [pow_mul]
    ring
  have hfloor : max 1 ⌊Real.logb 2 (2 * (2 : ℝ)^(x^4) / (μ/32))⌋₊ ≤ 2*x^4 := by
    refine max_le (by omega) (Nat.floor_le_of_le ?_)
    apply log_bound hp hm (by positivity) (a := x^4) (by omega)
    ring
  calc
    _ ≤ (136 * (4*x^4) + 3) * (2*x^4) := by gcongr
    _ ≤ 1094 * x^8 := by nlinarith [Nat.mul_le_mul_right (x^4) (show 1 ≤ x^4 by omega)]
    _ ≤ x^3 * x^8 := Nat.mul_le_mul_right _ ((show 1094 ≤ 16^3 by decide).trans
      (Nat.pow_le_pow_left hx _))
    _ ≤ x^110 := by rw [← pow_add]; exact Nat.pow_le_pow_right hx1 (by decide)

end Height.Work4
