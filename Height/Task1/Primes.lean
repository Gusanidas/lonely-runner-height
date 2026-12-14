module

public import Height.Core
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Data.Nat.Choose.Factorization

@[expose] public section

/-! Explicit estimates over arbitrary finite sets of primes. -/
namespace Height.Work1
open Real Finset
noncomputable section

lemma count_small_primes {P : Finset ℕ} {x : ℝ} (hx : 1 < x)
    (pr : ∀ p ∈ P, p.Prime) (size : ∀ p ∈ P, (p:ℝ) ≤ x) :
    (P.card:ℝ) ≤ 10*x / log x := by
  have sub : P ⊆ Nat.primesLE ⌊x⌋₊ :=
    fun p h => Nat.mem_primesLE.mpr ⟨Nat.le_floor (size p h),pr p h⟩
  have h := card_le_card sub
  rw [Nat.primesLE_card_eq_primeCounting] at h
  refine le_trans (Nat.cast_le.mpr h) ((Chebyshev.pi_le_log4_mul_div hx).trans ?_)
  have hx0 : 0 < x := by linarith
  have hl := log_pos hx
  have e := log_sqrt hx0.le
  have l4 : log 4 ≤ 3 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
  have sq := sq_sqrt hx0.le
  have est := log_le_sub_one_of_pos (sqrt_pos.mpr hx0)
  rw [e]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left est (sqrt_nonneg x),
    mul_le_mul_of_nonneg_right l4 hx0.le, sqrt_nonneg x]

lemma log_factorization (n : ℕ) :
    log n = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * log p := by
  rw [log_nat_eq_sum_factorization, Finsupp.sum, Nat.support_factorization]

private lemma double_factorial_order {p : ℕ} (hp : p.Prime) {x : ℝ} (h : (p:ℝ) ≤ x) :
    x ≤ 2 * ((Nat.factorial ⌊x⌋₊).factorization p : ℝ) * p := by
  let n := ⌊x⌋₊
  have small : n / p ≤ (Nat.factorial n).factorization p := by
    rw [Nat.factorization_factorial hp (show Nat.log p n < Nat.log p n + 2 by omega)]
    simpa only [pow_one] using
      (single_le_sum (f := fun i => n / p^i) (fun _ _ => Nat.zero_le _)
        (show 1 ∈ Ico 1 (Nat.log p n + 2) from mem_Ico.mpr ⟨le_rfl, by omega⟩))
  have a : 1 ≤ n / p := Nat.div_pos (Nat.le_floor h) hp.pos
  have b : n < (n/p+1)*p := (Nat.div_lt_iff_lt_mul hp.pos).mp (by omega)
  have le : n+1 ≤ 2 * (Nat.factorial n).factorization p * p :=
    Nat.le_trans b (Nat.mul_le_mul_right p (by omega))
  exact (Nat.lt_floor_add_one x).le.trans (by exact_mod_cast le)

theorem prime_log_sum {P : Finset ℕ} {x : ℝ} (hx : 1 < x)
    (pr : ∀ p ∈ P, p.Prime) (size : ∀ p ∈ P, (p:ℝ) ≤ x) :
    ∑ p ∈ P, log p / (p:ℝ) ≤ 2 * log x := by
  let n := ⌊x⌋₊
  have hx0 : 0 < x := by linarith
  have hn : 1 ≤ n := Nat.le_floor (by simpa using hx.le)
  have nx : (n:ℝ) ≤ x := Nat.floor_le hx0.le
  have sub : P ⊆ (Nat.factorial n).primeFactors := fun p h =>
    (pr p h).mem_primeFactors (Nat.dvd_factorial (pr p h).pos (Nat.le_floor (size p h)))
      (Nat.factorial_ne_zero n)
  have hfact : log (Nat.factorial n) ≤ x * log x := by
    have h := log_le_log (Nat.cast_pos (α := ℝ) |>.mpr (Nat.factorial_pos n))
      (Nat.cast_le.mpr (Nat.factorial_le_pow n))
    rw [Nat.cast_pow,log_pow] at h
    exact h.trans (mul_le_mul nx (log_le_log (by positivity) nx)
      (log_natCast_nonneg _) hx0.le)
  apply le_of_mul_le_mul_left _ hx0
  calc
    _ = ∑ p ∈ P, x * (log p / (p:ℝ)) := mul_sum ..
    _ ≤ ∑ p ∈ P, 2 * (((Nat.factorial n).factorization p:ℝ) * log p) := by
      apply sum_le_sum
      intro p h
      have pp := (pr p h).pos
      rw [← mul_div_assoc, div_le_iff₀ (by positivity : (0:ℝ) < p)]
      have key : x ≤ 2 * ((Nat.factorial n).factorization p:ℝ)*p :=
        double_factorial_order (pr p h) (size p h)
      linarith only [mul_le_mul_of_nonneg_right key (log_natCast_nonneg p)]
    _ ≤ 2 * log (Nat.factorial n) := by
      rw [← mul_sum, log_factorization]
      exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg sub
        (fun _ _ _ => mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _))) (by norm_num)
    _ ≤ _ := by linarith

theorem reciprocal_sum {P : Finset ℕ} {X Y : ℝ} (hy : 1 < Y) (hx : 1 < X)
    (xy : X ≤ Y^12) (pr : ∀ p ∈ P, p.Prime)
    (low : ∀ p ∈ P, Y ≤ p) (high : ∀ p ∈ P, (p:ℝ) ≤ X) :
    ∑ p ∈ P, 1/(p:ℝ) ≤ 24 := by
  have yp : 0 < Y := by linarith
  apply le_of_mul_le_mul_left _ (log_pos hy)
  rw [mul_sum]
  calc
    _ ≤ ∑ p ∈ P, log p / (p:ℝ) := by
      apply sum_le_sum
      intro p h
      rw [mul_one_div]
      exact div_le_div_of_nonneg_right (log_le_log yp (low p h)) (Nat.cast_nonneg _)
    _ ≤ 2*log X := prime_log_sum hx pr high
    _ ≤ _ := by
      have h := log_le_log (by linarith : 0 < X) xy
      rw [log_pow] at h
      norm_num at h
      linarith

end
end Height.Work1
