module

public import LonelyRunner.Sieve
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.SumIntegralComparisons
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section

open Finset Real MeasureTheory
open scoped ArithmeticFunction

namespace LonelyRunner

private theorem log_factorial_sum (n : ℕ) :
    log (n.factorial:ℝ) = ∑ j ∈ range n, log ((j:ℝ)+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ,Nat.cast_mul,log_mul (by positivity) (by positivity),ih,sum_range_succ]; push_cast; ring

/-- The factorial remainder for a real argument, including the first floor cell. -/
theorem factorial_remainder {x : ℝ} (hx : 0 ≤ x) :
    |log (⌊x⌋₊.factorial:ℝ) - (x*log x-x)| ≤ 1+2*log (x+1) := by
  have hlog := log_nonneg (by linarith : 1 ≤ x+1)
  rcases eq_or_lt_of_le hx with rfl | hx'
  · simp
  by_cases h : x < 1
  · have hf : ⌊x⌋₊ = 0 := Nat.floor_eq_zero.mpr h
    rw [hf,Nat.factorial_zero,Nat.cast_one,log_one,zero_sub,abs_neg,abs_le]
    have hb := mul_le_mul_of_nonneg_right (log_le_sub_one_of_pos (inv_pos.mpr hx')) hx
    rw [log_inv,sub_mul,inv_mul_cancel₀ hx'.ne',one_mul] at hb
    have hl := log_nonpos hx h.le
    constructor <;> nlinarith [mul_nonpos_of_nonneg_of_nonpos hx hl]
  · let n := ⌊x⌋₊
    have hn : 1 ≤ n := Nat.le_floor (by simpa using le_of_not_gt h)
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    have hnx : (n:ℝ) ≤ x := Nat.floor_le hx
    have hxn : x < (n:ℝ)+1 := Nat.lt_floor_add_one _
    have hmono : MonotoneOn log (Set.Icc (1:ℝ) (1+k)) := fun _ hx _ _ hle => log_le_log (zero_lt_one.trans_le hx.1) hle
    have hsum : (∑ i ∈ range k, log (1+(i:ℝ))) + log n = log (n.factorial:ℝ) := by
      rw [hk,log_factorial_sum,sum_range_succ]; push_cast; simp only [add_comm (1:ℝ)]
    have hsum' : (∑ i ∈ range k, log (1+((i+1:ℕ):ℝ))) = log (n.factorial:ℝ) := by
      rw [hk,log_factorial_sum,sum_range_succ']; simp only [Nat.cast_zero,zero_add,log_one,add_zero,add_comm (1:ℝ)]
    have hupper := hmono.sum_le_integral
    have hlower := hmono.integral_le_sum
    have hnk : (1:ℝ)+k = n := by rw [hk]; push_cast; ring
    rw [integral_log,hnk,log_one] at hupper hlower
    rw [hsum'] at hlower
    have hnx' : (0:ℝ) < n := by exact_mod_cast hn
    have hflo : (n:ℝ)*log n-n ≤ x*log x-x := by
      have H := intervalIntegral.integral_nonneg (μ := volume) hnx (fun y hy => log_nonneg ((by exact_mod_cast hn : (1:ℝ) ≤ n).trans hy.1))
      rw [integral_log] at H; linarith
    have hfhi : x*log x-x - ((n:ℝ)*log n-n) ≤ log (x+1) := by
      have hi := intervalIntegral.integral_mono_on hnx (intervalIntegral.intervalIntegrable_log' (a := (n:ℝ)) (b := x))
        (intervalIntegrable_const (c := log (x+1))) (fun y hy => log_le_log (hnx'.trans_le hy.1) (by linarith [hy.2]))
      rw [integral_log,intervalIntegral.integral_const,smul_eq_mul] at hi
      nlinarith [mul_nonneg (by linarith : 0 ≤ 1-(x-n)) hlog]
    have HL := log_le_log hnx' (by linarith : (n:ℝ) ≤ x+1)
    change |log (n.factorial:ℝ) - _| ≤ _
    rw [abs_le]; constructor <;> linarith

/-- Exact expansion of the log factorial into prime-power weights. -/
theorem factorial_vonMangoldt_sum (n : ℕ) :
    log (n.factorial:ℝ) = ∑ d ∈ Ioc 0 n, (n/d:ℕ)*ArithmeticFunction.vonMangoldt d := by
  classical
  have hlog : log (n.factorial:ℝ) = ∑ j ∈ Ioc 0 n, log (j:ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.factorial_succ,Nat.cast_mul,log_mul (by positivity) (by positivity), ih,← insert_Ioc_right_eq_Ioc_add_one (Nat.zero_le n),sum_insert (by simp)]
  rw [hlog]
  have he (j : ℕ) (hj : j ∈ Ioc 0 n) : log (j:ℝ) = ∑ d ∈ Ioc 0 n, if d ∣ j then ArithmeticFunction.vonMangoldt d else 0 := by
    rw [← sum_filter,← ArithmeticFunction.vonMangoldt_sum]
    congr 1; ext d
    have hjp := (mem_Ioc.mp hj).1
    simp only [Nat.mem_divisors,mem_filter,mem_Ioc, hjp.ne', ne_eq, not_false_eq_true,and_true]
    exact ⟨fun h => ⟨⟨Nat.pos_of_dvd_of_pos h hjp,(Nat.le_of_dvd hjp h).trans (mem_Ioc.mp hj).2⟩,h⟩,And.right⟩
  rw [sum_congr rfl he, sum_comm]
  apply sum_congr rfl; intro d _
  rw [← sum_filter, sum_const,Nat.Ioc_filter_dvd_card_eq_div,nsmul_eq_mul]

end LonelyRunner
