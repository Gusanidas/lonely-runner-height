module

public import LonelyRunner.SieveQuadratic
public import LonelyRunner.SelbergInversion
public import LonelyRunner.SelbergDenominator

@[expose] public section

namespace LonelyRunner

open Finset
open scoped ArithmeticFunction.Moebius

/-- The diagonalization for the optimal weights has main coefficient exactly `1/G`. -/
theorem selberg_main_coefficient {z : ℕ} (hz : 0 < z) :
    (∑ d ∈ Ioc 0 z, ∑ e ∈ Ioc 0 z, sieveWeight z d*sieveWeight z e/(Nat.lcm d e:ℝ)) =
      1/sieveDenom z := by
  rw [divisor_quadratic_form]
  have hG := sieveDenom_pos hz
  have H (r : ℕ) (hr : r ∈ Ioc 0 z) :
      (r.totient:ℝ)*(∑ d ∈ Ioc 0 z, if r ∣ d then sieveWeight z d/d else 0)^2 =
        if Squarefree r then (1/(r.totient:ℝ))/(sieveDenom z)^2 else 0 := by
    rw [sieveWeight_inversion _ _ (Finset.mem_Ioc.mp hr).1]
    by_cases h : Squarefree r
    · have hμ : (μ r:ℝ)^2=1 := by exact_mod_cast ArithmeticFunction.moebius_sq_eq_one_of_squarefree h
      have hφ : (r.totient:ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (Finset.mem_Ioc.mp hr).1).ne'
      simp only [sieveSupport,Finset.mem_filter,hr,h,and_self,ite_true,div_pow,hμ]
      field_simp [hφ,hG.ne']
    · simp [sieveSupport,h]
  rw [Finset.sum_congr rfl H,← Finset.sum_filter,← Finset.sum_div]
  change sieveDenom z/sieveDenom z^2=1/sieveDenom z
  field_simp [hG.ne']

/-- The Selberg upper bound with the error term required by the large-`X` branch. -/
theorem rough_sieve_upper {z M X : ℕ} (hz : 0 < z) (hzM : z ≤ M) :
    ((roughUpTo M X).card:ℝ) < X/sieveDenom z+(4*z/sieveDenom z)^2 := by
  have H := rough_sieve_quadratic z M X hz hzM _ (sieveWeight_one hz)
  rw [selberg_main_coefficient hz,mul_one_div] at H
  exact H.trans_lt (add_lt_add_right (pow_lt_pow_left₀ (sieveWeight_norm hz) (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (by decide : 2 ≠ 0)) _)

/-- The density of rough integers is uniformly bounded past the prime interval. -/
theorem rough_density_sieve_range {e X : ℕ} (he : 2 ≤ e) (hX : (2^e)^2 ≤ X) :
    ((roughUpTo (2^e) X).card:ℝ) ≤
      (1/(((e:ℝ)-2)*Real.log 2+1/2) + 1/(((e:ℝ)-2)*Real.log 2+1/2)^2)*X := by
  let z := 2^(e-2)
  let h := ((e:ℝ)-2)*Real.log 2 + 1/2
  have hz : 0 < z := by dsimp [z]; positivity
  have hpow : 4*z=2^e := by
    change 2^2*2^(e-2)=(_ : ℕ); rw [← pow_add]; congr 1; omega
  have hlim : z ≤ 2^e := by omega
  have hnum : ((4:ℝ)*z)^2 ≤ X := by exact_mod_cast (hpow ▸ hX : (4*z)^2 ≤ X)
  have hh : 0 < h := by
    have H : (2:ℝ) ≤ e := by exact_mod_cast he
    dsimp [h]; positivity
  have hG : h ≤ sieveDenom z := by
    apply le_of_lt
    simpa [z,h,Nat.cast_pow,Nat.cast_ofNat,Real.log_pow,Nat.cast_sub he] using (sieveDenom_log_lower hz)
  have H := rough_sieve_upper (X := X) hz hlim
  change _ ≤ (1/h + 1/h^2)*X
  calc
    _ ≤ (X:ℝ)/sieveDenom z + ((4*z:ℝ)/sieveDenom z)^2 := H.le
    _ ≤ (X:ℝ)/h + X/h^2 := by
      rw [div_pow]; apply add_le_add
      · exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) hh hG
      · exact div_le_div₀ (by positivity) hnum (by positivity) (pow_le_pow_left₀ hh.le hG 2)
    _ = _ := by ring

/-- R3's common density bound at both separation exponents throughout the packing domain. -/
theorem rough_density_all {e X : ℕ} (he : e = 53 ∨ e = 87) (hX : 2^e ≤ X) :
    ((roughUpTo (2^e) X).card:ℝ) ≤
      max ((1024/1000)/((e:ℝ)*Real.log 2) + 1/(2:ℝ)^e)
        (1/(((e:ℝ)-2)*Real.log 2+1/2) + 1/(((e:ℝ)-2)*Real.log 2+1/2)^2)*X := by
  by_cases h : X ≤ (2^e)^2
  · exact (rough_density_prime_range he hX h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · exact (rough_density_sieve_range (by omega : 2 ≤ e) (le_of_not_ge h)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end LonelyRunner
