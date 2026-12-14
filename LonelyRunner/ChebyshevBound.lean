module

public import Mathlib.Algebra.Order.Floor.Semifield
public import LonelyRunner.PrimeFactorial

@[expose] public section

open Finset Real MeasureTheory

namespace LonelyRunner

private def factorialCombination (f : ℕ → ℝ) : ℝ :=
  f 1 - f 2 - f 3 - f 5 - f 7 + f 10 + f 14 + f 30 - f 42 - f 210

private theorem factorial_sum_upto (n k : ℕ) :
    log ((n/k).factorial:ℝ) = ∑ q ∈ Ioc 0 n, (((n/q)/k:ℕ):ℝ)*ArithmeticFunction.vonMangoldt q := by
  rw [factorial_vonMangoldt_sum]
  have he (q : ℕ) : n/q/k = n/k/q := by rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,mul_comm]
  simp_rw [he]
  apply Finset.sum_subset (Ioc_subset_Ioc_right (Nat.div_le_self n k))
  intro q hq hnot
  have hpos := (Finset.mem_Ioc.mp hq).1
  have hlt : n/k < q := by simpa [hpos] using hnot
  rw [Nat.div_eq_of_lt hlt, Nat.cast_zero,zero_mul]

private theorem combination_expansion (n : ℕ) :
    factorialCombination (fun k => log ((n/k).factorial:ℝ)) =
      ∑ q ∈ Ioc 0 n, (chebyshevStep (n/q):ℝ)*ArithmeticFunction.vonMangoldt q := by
  unfold factorialCombination
  simp only [factorial_sum_upto,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro q _
  unfold chebyshevStep; simp only [Int.cast_sub,Int.cast_add,Int.cast_natCast,Nat.div_one]; ring

private theorem psi_band (n : ℕ) :
    Chebyshev.psi n - Chebyshev.psi (n/6:ℕ) ≤ factorialCombination (fun k => log ((n/k).factorial:ℝ)) := by
  have hs : Ioc 0 (n/6) ⊆ Ioc 0 n := Ioc_subset_Ioc_right (Nat.div_le_self _ _)
  have hf : (Ioc 0 n).filter (fun q => ¬n/6 < q) = Ioc 0 (n/6) := by
    ext q; simp only [Finset.mem_filter, Finset.mem_Ioc, not_lt]; constructor
    · intro h; exact ⟨h.1.1,h.2⟩
    · intro h; exact ⟨⟨h.1,h.2.trans (Nat.div_le_self _ _)⟩,h.2⟩
  have he : Chebyshev.psi n - Chebyshev.psi (n/6:ℕ) =
      ∑ q ∈ Ioc 0 n, (if n/6 < q then ArithmeticFunction.vonMangoldt q else 0) := by
    simp only [Chebyshev.psi,Nat.floor_natCast, ← Finset.sum_filter]
    rw [← hf, ← Finset.sum_filter_add_sum_filter_not (Ioc 0 n) (fun q => n/6 < q) ArithmeticFunction.vonMangoldt]
    abel
  rw [he,combination_expansion]
  apply Finset.sum_le_sum; intro q hq
  obtain ⟨hq0,hqn⟩ := Finset.mem_Ioc.mp hq
  have hdiv : 1 ≤ n/q := (Nat.le_div_iff_mul_le hq0).mpr (by simpa using hqn)
  have hcond : n/q < 6 ↔ n/6 < q := by rw [Nat.div_lt_iff_lt_mul hq0, Nat.div_lt_iff_lt_mul (by decide : 0 < 6), mul_comm]
  have H := chebyshevStep_lower (n/q)
  by_cases h : n/6 < q
  · simp [hdiv,hcond,h] at H ⊢
    calc
      _ = 1*ArithmeticFunction.vonMangoldt q := (one_mul _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast H) ArithmeticFunction.vonMangoldt_nonneg
  · simp [hdiv,hcond,h] at H ⊢
    exact mul_nonneg (by exact_mod_cast H) ArithmeticFunction.vonMangoldt_nonneg

private theorem combination_bound (n : ℕ) (hn : 0 < n) :
    factorialCombination (fun k => log ((n/k).factorial:ℝ)) ≤ n*chebyshevSlope + 10*(1+2*log (n+1)) := by
  let F (t : ℝ) := t*log t-t
  let e (k : ℕ) := log ((n/k).factorial:ℝ) - F ((n:ℝ)/k)
  let C := 1+2*log ((n:ℝ)+1)
  have h (k : ℕ) (hk : 0 < k) : |e k| ≤ C := by
    have H := factorial_remainder (x := (n:ℝ)/k) (by positivity)
    have he : ⌊(n:ℝ)/k⌋₊ = n/k := by rw [Nat.floor_div_natCast, Nat.floor_natCast]
    rw [he] at H
    exact H.trans (by dsimp [C]; gcongr; exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hk))
  have hid : factorialCombination (fun k => F ((n:ℝ)/k)) = n*chebyshevSlope := by
    dsimp [factorialCombination,F,chebyshevSlope]; simp only [Nat.cast_one,div_one]
    simp only [log_div (by exact_mod_cast hn.ne' : (n:ℝ) ≠ 0) (by norm_num : (2:ℝ) ≠ 0),
      log_div (by exact_mod_cast hn.ne' : (n:ℝ) ≠ 0) (by norm_num : (3:ℝ) ≠ 0),
      log_div (by exact_mod_cast hn.ne' : (n:ℝ) ≠ 0) (by norm_num : (5:ℝ) ≠ 0),
      log_div (by exact_mod_cast hn.ne' : (n:ℝ) ≠ 0) (by norm_num : (7:ℝ) ≠ 0),
      log_div (by exact_mod_cast hn.ne' : (n:ℝ) ≠ 0) (by norm_num : (10:ℝ) ≠ 0),
      log_div (by exact_mod_cast hn.ne' : (n:ℝ) ≠ 0) (by norm_num : (14:ℝ) ≠ 0),
      log_div (by exact_mod_cast hn.ne' : (n:ℝ) ≠ 0) (by norm_num : (30:ℝ) ≠ 0),
      log_div (by exact_mod_cast hn.ne' : (n:ℝ) ≠ 0) (by norm_num : (42:ℝ) ≠ 0),
      log_div (by exact_mod_cast hn.ne' : (n:ℝ) ≠ 0) (by norm_num : (210:ℝ) ≠ 0)]; ring
  have heach (k : ℕ) : log ((n/k).factorial:ℝ) = F ((n:ℝ)/k) + e k := by dsimp [e]; ring
  rw [← hid]; unfold factorialCombination
  simp_rw [heach]
  change _ ≤ _ + 10*C
  linarith only [(abs_le.mp (h 1 (by decide))).2,(abs_le.mp (h 2 (by decide))).1,
    (abs_le.mp (h 3 (by decide))).1,(abs_le.mp (h 5 (by decide))).1,(abs_le.mp (h 7 (by decide))).1,
    (abs_le.mp (h 10 (by decide))).2,(abs_le.mp (h 14 (by decide))).2,(abs_le.mp (h 30 (by decide))).2,
    (abs_le.mp (h 42 (by decide))).1,(abs_le.mp (h 210 (by decide))).1]

/-- The ten-factorial comparison with an explicit square-root remainder. -/
theorem psi_mod210 (n : ℕ) : Chebyshev.psi n ≤ (1074/1000:ℝ)*n + 100*Real.sqrt n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [Chebyshev.psi]
    have hb := (psi_band n).trans (combination_bound n hn)
    have prev := ih (n/6) (Nat.div_lt_self hn (by decide))
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hroot : 1 ≤ Real.sqrt n := (Real.one_le_sqrt).mpr hn'
    have hlog : Real.log ((n:ℝ)+1) ≤ 2*Real.sqrt n := by
      have H := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr (by positivity : 0 < (n:ℝ)+1))
      rw [Real.log_sqrt (by positivity)] at H
      have Hadd : Real.sqrt ((n:ℝ)+1) ≤ Real.sqrt n + 1 := by
        apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
        nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (n:ℝ)+1), Real.sq_sqrt (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
      linarith
    have hdiv : ((n/6 : ℕ):ℝ)*6 ≤ n := by exact_mod_cast Nat.div_mul_le_self n 6
    have hsmall : Real.sqrt (n/6:ℕ) ≤ Real.sqrt n / 2 := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
      rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]; nlinarith only [hdiv,Nat.cast_nonneg (α := ℝ) (n/6)]
    have hsl := mul_le_mul_of_nonneg_right chebyshevSlope_bound.le (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    nlinarith only [hb,prev,hlog,hroot,hdiv,hsmall,hsl]

/-- The elementary estimate needed on the infinite prime tail beyond the finite table. -/
theorem theta_tail_mod210 {x : ℝ} (hx : (2:ℝ)^20 ≤ x) : Chebyshev.theta x ≤ (6/5)*x := by
  have hx0 : 0 ≤ x := by linarith [show (0:ℝ) ≤ 2^20 by norm_num]
  have hp := psi_mod210 ⌊x⌋₊
  rw [← Chebyshev.psi_eq_psi_coe_floor] at hp
  have hs : Real.sqrt x ≤ x/1024 := by
    have hl : 1024 ≤ Real.sqrt x := (Real.le_sqrt (by norm_num) hx0).mpr (by norm_num at hx ⊢; exact hx)
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (Real.sqrt_nonneg x),Real.sq_sqrt hx0]
  have hfl := Nat.floor_le hx0
  have hh := Real.sqrt_le_sqrt hfl
  exact (Chebyshev.theta_le_psi x).trans (by nlinarith only [hp,hfl,hh,hs,hx0])

end LonelyRunner
