module

public import LonelyRunner.PrimeRemainder

@[expose] public section

namespace LonelyRunner

open Real Finset

private theorem powers_tail (P : Finset ℕ) (t : ℕ → ℝ)
    (hp : ∀ p ∈ P,p.Prime ∧ 2^20 < p) (ht : ∀ p ∈ P, FeasibleMissing p (t p))
    (w v c g : ℝ) (hw : 0 ≤ w) (hv : 1 < v) (hwv : (11/12)*w=v)
    (hc : (678006/100000:ℝ)^w ≤ c) (hg : ((2:ℝ)^20)^(1-v) ≤ g) :
    (∑ p ∈ P,(t p)^w) ≤ c*((6/5)*v*g/((v-1)*(20*(69314/100000)))) := by
  let N := (2:ℝ)^20
  have H := large_prime_tail P (N := N) (v := v) le_rfl hv
    (fun p h => ⟨(hp p h).1,by dsimp [N]; exact_mod_cast (hp p h).2⟩)
  have hc' : 0 ≤ c := (Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 678006/100000) _).trans hc
  have hlog : 20*(69314/100000) ≤ log N := by
    dsimp [N]; rw [Real.log_pow]; norm_num only [Nat.cast_ofNat]; linarith only [Real.log_two_gt_d9]
  have hden : 0 < (v-1)*(20*(69314/100000)) := by positivity
  have hcoef : 0 ≤ (6/5)*v := by positivity
  have HH : (∑ p ∈ P,(p:ℝ)^(-v)) ≤ (6/5)*v*g/((v-1)*(20*(69314/100000))) :=
    H.trans (div_le_div₀ (mul_nonneg hcoef ((Real.rpow_nonneg (by positivity : 0 ≤ N) _).trans hg))
      (mul_le_mul_of_nonneg_left hg hcoef) hden (mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr hv.le)))
  have he (p : ℕ) (hm : p ∈ P) : (t p)^w ≤ (678006/100000:ℝ)^w*(p:ℝ)^(-v) := by
    have H := Real.rpow_le_rpow (ht _ hm).1 (tail_missing_bound (hp _ hm).2.le (ht _ hm)) hw
    rw [primeDecay, Real.mul_rpow (by norm_num : (0:ℝ) ≤ 678006/100000) (Real.rpow_nonneg (Nat.cast_nonneg p) _),← Real.rpow_mul (Nat.cast_nonneg p),
      show (-(11/12):ℝ)*w = -v by rw [neg_mul,hwv]] at H
    exact H
  have H1 := Finset.sum_le_sum he
  rw [← Finset.mul_sum] at H1
  exact H1.trans (mul_le_mul hc HH (Finset.sum_nonneg fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _) hc')

/-- Both prime-tail costs above the finite table, in units of one billionth. -/
theorem prime_tail_costs (P : Finset ℕ) (t : ℕ → ℝ)
    (hp : ∀ p ∈ P,p.Prime ∧ 2^20 < p) (ht : ∀ p ∈ P,FeasibleMissing p (t p)) :
    (∑ p ∈ P,(t p)^(14/10:ℝ)) ≤ 112529000/10^9 ∧ (∑ p ∈ P,(t p)^2) ≤ 84151/10^9 := by
  have root (a b : ℕ) (hb : 0 < b) (R : ℚ) (hr : 0 ≤ R) (H : (1/(2:ℚ)^20)^a ≤ R^b) :
      ((2:ℝ)^20)^(-((a:ℝ)/b)) ≤ (R:ℝ) := by
    have J := rpow_upper_witness (a := a) (b := b) (show (0:ℝ) ≤ 1/2^20 by norm_num)
      (show (0:ℝ) ≤ R by exact_mod_cast hr) hb (by
        simpa only [Rat.cast_le,Rat.cast_div,Rat.cast_one,Rat.cast_pow,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr H)
    rw [one_div,Real.inv_rpow (by norm_num)] at J; rwa [Real.rpow_neg (by norm_num)]
  have CR : (678006/100000:ℝ)^(14/10:ℝ) ≤ 14578973684000/10^12 := by
    have H := rpow_upper_witness (a := 7) (b := 5) (show (0:ℝ) ≤ 678006/100000 by norm_num)
      (show (0:ℝ) ≤ 14578973684000/10^12 by norm_num) (by decide) (by norm_num)
    norm_num at H ⊢; exact H
  have GR := root 17 60 (by decide) (19686266405/10^12) (by decide +kernel) (by decide +kernel)
  have GA := root 5 6 (by decide) (9612435/10^12) (by decide +kernel) (by decide +kernel)
  have HR := powers_tail P t hp ht (14/10) (77/60) (14578973684000/10^12) (19686266405/10^12)
    (by norm_num) (by norm_num) (by norm_num) CR (by norm_num at GR ⊢; exact GR)
  have HA := powers_tail P t hp ht 2 (11/6) (45969213603601/10^12) (9612435/10^12)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num at GA ⊢; exact GA)
  exact ⟨HR.trans (by norm_num),(by simpa only [Real.rpow_two] using HA : (∑ p ∈ P,(t p)^2) ≤ _).trans (by norm_num)⟩

end LonelyRunner
