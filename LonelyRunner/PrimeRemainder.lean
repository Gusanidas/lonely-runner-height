module

public import LonelyRunner.PrimeBand
public import LonelyRunner.PrimeTail
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

namespace LonelyRunner

open Finset

/-- At the last block, one further iteration preserves the prime-dependent factor
rather than replacing it by its value at the cutoff. -/
theorem proportional_prime_bound (b : PrimeBlock) (hv : b.Numeric) {p : ℕ} (hp : b.lower ≤ p)
    {t : ℝ} (ht : FeasibleMissing p t) (root coeff : ℚ) (hr : 0 ≤ root) (hc : 0 ≤ coeff)
    (hu : b.bound^2 ≤ root^5)
    (hd : 0 < 14/10-4/10*b.bound-root)
    (hpow : (2/(14/10-4/10*b.bound-root))^10 ≤ (coeff*(1-b.seed.decay)/2)^3) :
    t ≤ (coeff:ℝ)*primeDecay p := by
  let x := primeDecay p
  let D : ℝ := 14/10-4/10*(b.bound:ℝ)-(root:ℝ)
  have hD : 0 < D := by dsimp [D]; simpa only [Rat.cast_zero,Rat.cast_div,Rat.cast_ofNat,Rat.cast_sub,Rat.cast_mul] using (Rat.cast_lt (K := ℝ)).mpr hd
  have hB := b.iterated hv hp ht.2.1 ht.2.2
  have hpos : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hx : x ≤ b.seed.decay := (PrimeSeed.bounds hv.1 hp).1
  have hx1 : (b.seed.decay:ℝ) < 1 := by exact_mod_cast hv.1.2.2.1
  have hx1' : x < 1 := hx.trans_lt hx1
  have hr' := rpow_upper_witness (a := 2) (b := 5) (show (0:ℝ) ≤ b.bound by exact_mod_cast hv.2.2.1)
    (show (0:ℝ) ≤ root by exact_mod_cast hr) (by decide) (by exact_mod_cast hu)
  have hmono : D ≤ 14/10-4/10*(b.bound:ℝ)-(b.bound:ℝ)^(4/10:ℝ) := by
    norm_num only [Nat.cast_ofNat] at hr'; dsimp [D]; norm_num only [show (4/10:ℝ)=2/5 by norm_num]; linarith
  have HH := ht.2.2 b.bound hB (hD.trans_le hmono)
  let a := 2*x/(1-x)
  have ha : 0 ≤ a := div_nonneg (by positivity) (sub_nonneg.mpr hx1'.le)
  have hcoeff : (0:ℝ) ≤ coeff := by exact_mod_cast hc
  have hcap : (2/D)^(10/3:ℝ) ≤ (coeff:ℝ)*(1-(b.seed.decay:ℝ))/2 := by
    have H := rpow_upper_witness (y := (coeff:ℝ)*(1-(b.seed.decay:ℝ))/2) (a := 10) (b := 3) (show 0 ≤ 2/D by positivity)
      (div_nonneg (mul_nonneg hcoeff (sub_nonneg.mpr hx1.le)) (by norm_num)) (by decide) (by
        dsimp [D]; simpa only [Rat.cast_div,Rat.cast_ofNat,Rat.cast_pow,Rat.cast_sub,Rat.cast_mul,Rat.cast_one] using (Rat.cast_le (K := ℝ)).mpr hpow)
    exact H
  have hnext : (2*a^(3/10:ℝ)/D)^(10/3:ℝ) = (2/D)^(10/3:ℝ)*a := by
    rw [show 2*a^(3/10:ℝ)/D=(2/D)*a^(3/10:ℝ) by ring,Real.mul_rpow (by positivity : 0 ≤ 2/D) (Real.rpow_nonneg ha _),
      ← Real.rpow_mul ha, show (3/10:ℝ)*(10/3)=1 by norm_num,Real.rpow_one]
  calc
    _ ≤ _ := HH
    _ ≤ (2*a^(3/10:ℝ)/D)^(10/3:ℝ) := Real.rpow_le_rpow (div_nonneg (by positivity) (hD.trans_le hmono).le)
      (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2*a^(3/10:ℝ)) hD hmono) (by norm_num)
    _ = _ := hnext
    _ ≤ ((coeff:ℝ)*(1-(b.seed.decay:ℝ))/2)*a := mul_le_mul_of_nonneg_right hcap ha
    _ ≤ ((coeff:ℝ)*(1-x)/2)*a := mul_le_mul_of_nonneg_right (by gcongr) ha
    _ = _ := by dsimp [a,x]; field_simp [show 1-primeDecay p ≠ 0 from (sub_pos.mpr hx1').ne']

private def cutoff : PrimeBlock := ⟨1048576, 1048577, 0, 55851709266653, 32098009080333629, 618481269418145306, 501838688465535343, 1507540606913340285, 5049046232109, 7773546247, [(6774222252558655422,1125606504137174), (380282614485167321,385397198915309), (247693867928372216,378763301453505), (245979543306775384,378678561432341), (245957528807661431,378677473412540), (245957246133204021,378677459441983), (245957242503561377,378677459262596), (245957242456955453,378677459260293), (245957242456357118,378677459260264), (245957242456349584,378677459260263)], []⟩

private theorem cutoff_ok : cutoff.Numeric := by decide +kernel

theorem tail_missing_bound {p : ℕ} (hp : 2^20 ≤ p) {t : ℝ} (ht : FeasibleMissing p t) :
    t ≤ (678006/100000)*primeDecay p := by
  have H := proportional_prime_bound cutoff cutoff_ok hp ht (PrimeBlock.q 245957242456349324) (678006/100000)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  simpa only [Rat.cast_div,Rat.cast_ofNat] using H

end LonelyRunner
