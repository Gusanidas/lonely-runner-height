module

public import LonelyRunner.ChebyshevBound
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section

open MeasureTheory Set Real

namespace LonelyRunner

/-- The infinite-tail estimate of R3 Section 2, uniformly for every finite
collection of primes above the cutoff. This includes all primes of a finite graph. -/
theorem large_prime_tail (P : Finset ℕ) {N v : ℝ} (hN : (2:ℝ)^20 ≤ N) (hv : 1 < v)
    (hp : ∀ p  ∈ P, p.Prime ∧ N < (p:ℝ)) :
    ∑ p ∈ P, (p:ℝ)^(-v) ≤ (6/5)*v*N^(1-v)/((v-1)*log N) := by
  have hN0 : 1 < N := by norm_num at hN; linarith
  have hN' := zero_lt_one.trans hN0
  have hv' := zero_lt_one.trans hv
  let f (p : ℕ) (x : ℝ) := (Ioi (p:ℝ)).indicator (fun z => log (p:ℝ)*z^(-v-1)) x
  have hint (p : ℕ) : IntegrableOn (f p) (Ioi N) :=
    ((integrableOn_Ioi_rpow_of_lt (by linarith : -v-1 < -1) hN').const_mul (log (p:ℝ))).indicator measurableSet_Ioi
  have he (p : ℕ) (hpp : p ∈ P) : ∫ t in Ioi N, f p t = log (p:ℝ)*(p:ℝ)^(-v)/v := by
    have hp0 := hN'.trans (hp p hpp).2
    rw [show (f p) = (Ioi (p:ℝ)).indicator (fun z => log (p:ℝ)*z^(-v-1)) from rfl, setIntegral_indicator measurableSet_Ioi,
      inter_eq_right.mpr (Ioi_subset_Ioi (hp p hpp).2.le), integral_const_mul,
      integral_Ioi_rpow_of_lt (by linarith : -v-1 < -1) hp0]
    rw [show -v-1+1 = -v by ring]; ring
  have hpt (x : ℝ) (hx : x ∈ Ioi N) : (∑ p ∈ P, f p x) ≤ (6/5)*x^(-v) := by
    let S := P.filter (fun p : ℕ => (p:ℝ) < x)
    have heq : ∑ p ∈ P, f p x = (∑ p ∈ S, log (p:ℝ))*x^(-v-1) := by
      rw [Finset.sum_mul,Finset.sum_filter]; apply Finset.sum_congr rfl; intro p _; by_cases h : (p:ℝ)<x <;> simp [f,h]
    have hsub : S ⊆ Nat.primesLE ⌊x⌋₊ := by
      intro p hh; obtain ⟨hm,hl⟩ := Finset.mem_filter.mp hh
      exact Nat.mem_primesLE.mpr ⟨Nat.le_floor hl.le,(hp p hm).1⟩
    have hs : ∑ p ∈ S, log (p:ℝ) ≤ Chebyshev.theta x := by
      rw [Chebyshev.theta_eq_sum_primesLE]
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro p hh _; exact log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primesLE hh).one_le)
    have hx0 := hN'.trans hx
    rw [heq]
    calc
      _ ≤ ((6/5)*x)*x^(-v-1) := mul_le_mul_of_nonneg_right (hs.trans (theta_tail_mod210 (hN.trans hx.le))) (Real.rpow_nonneg hx0.le _)
      _ = _ := by rw [mul_assoc, mul_comm x, ← Real.rpow_add_one hx0.ne', sub_add_cancel]
  have Hi : IntegrableOn (fun t => ∑ p ∈ P, f p t) (Ioi N) := integrable_finsetSum _ (fun p _ => hint p)
  have H := setIntegral_mono_on Hi ((integrableOn_Ioi_rpow_of_lt (by linarith : -v < -1) hN').const_mul (6/5)) measurableSet_Ioi hpt
  rw [integral_finsetSum _ (fun p _ => hint p), Finset.sum_congr rfl he, integral_const_mul,
    integral_Ioi_rpow_of_lt (by linarith : -v < -1) hN'] at H
  have hs : ∑ p ∈ P, log N*(p:ℝ)^(-v)/v ≤ ∑ p ∈ P, log (p:ℝ)*(p:ℝ)^(-v)/v := by
    apply Finset.sum_le_sum; intro p hp'
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (log_le_log hN' (hp p hp').2.le)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)) hv'.le
  rw [← Finset.sum_div, ← Finset.mul_sum] at hs
  have hh := hs.trans H
  rw [div_le_iff₀ hv'] at hh
  have heq : (6/5:ℝ)*(-(N^(-v+1))/(-v+1))*v = ((6/5)*v*N^(1-v))/(v-1) := by
    rw [show -v+1=1-v by ring]
    have Hden : -(N^(1-v))/(1-v) = N^(1-v)/(v-1) := by
      rw [← neg_div_neg_eq (N^(1-v)) (v-1), neg_sub]
    rw [Hden]; ring
  rw [heq, le_div_iff₀ (sub_pos.mpr hv)] at hh
  apply (le_div_iff₀ (mul_pos (sub_pos.mpr hv) (log_pos hN0))).mpr
  nlinarith only [hh]

end LonelyRunner
