module

public import LonelyRunner.PrimeReference

@[expose] public section

namespace LonelyRunner

/-- An arithmetic upper bound for a fractional power, checked using integer exponents. -/
theorem rpow_upper_witness {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {a b : ℕ} (hb : 0 < b)
    (H : x^a ≤ y^b) : x^((a:ℝ)/b) ≤ y := by
  apply le_of_pow_le_pow_left₀ (n := b) hb.ne' hy
  rw [← Real.rpow_mul_natCast hx,div_mul_cancel₀ _ (by exact_mod_cast hb.ne'),Real.rpow_natCast]; exact H

/-- A seed certificate for every prime at or above the specified lower endpoint. -/
structure PrimeSeed where
  lower : ℕ
  decay : ℚ
  root : ℚ
  off : ℚ
  arm : ℚ
  start : ℚ
  deriving DecidableEq

def PrimeSeed.Valid (s : PrimeSeed) : Prop :=
  0 < s.lower ∧ 0 < s.decay ∧ s.decay < 1 ∧ 0 ≤ s.root ∧ s.root < 1 ∧
  0 ≤ s.off ∧ s.off < 1 ∧ 0 ≤ s.arm ∧ 0 ≤ s.start ∧ s.start ≤ 1 ∧
  1 ≤ s.decay^12*(s.lower:ℚ)^11 ∧ s.decay ≤ s.root^2 ∧
  (2*s.root/(1-s.root))^3 ≤ s.off^5 ∧ (2*s.decay/(1-s.decay))^3 ≤ s.arm^10 ∧
  (1-s.start)^2 ≤ (1-s.off)^5

instance (s : PrimeSeed) : Decidable s.Valid := by unfold PrimeSeed.Valid; infer_instance

private theorem frac_monotone {x y : ℝ} (hxy : x ≤ y) (hy : y < 1) :
    2*x/(1-x) ≤ 2*y/(1-y) := by
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith only [hxy]

theorem PrimeSeed.bounds {s : PrimeSeed} (hs : s.Valid) {p : ℕ} (hp : s.lower ≤ p) :
    let x := primeDecay p
    x ≤ (s.decay:ℝ) ∧ (2*x/(1-x))^(3/10:ℝ) ≤ (s.arm:ℝ) ∧
    1-(1-(2*Real.sqrt x/(1-Real.sqrt x))^(6/10:ℝ))^(5/2:ℝ) ≤ (s.start:ℝ) := by
  obtain ⟨hl,hd,hd1,hr,hr1,hk,hk1,hh,ht,ht1,hdpow,hrpow,hkpow,hhpow,htpow⟩ := hs
  have hp0 : (0:ℝ) < p := by exact_mod_cast hl.trans_le hp
  have hd0 : (0:ℝ) < s.decay := by exact_mod_cast hd
  have hd1' : (s.decay:ℝ) < 1 := by exact_mod_cast hd1
  have hr0 : (0:ℝ) ≤ s.root := by exact_mod_cast hr
  have hr1' : (s.root:ℝ) < 1 := by exact_mod_cast hr1
  have hk0 : (0:ℝ) ≤ s.off := by exact_mod_cast hk
  have hk1' : (s.off:ℝ) < 1 := by exact_mod_cast hk1
  have hh0 : (0:ℝ) ≤ s.arm := by exact_mod_cast hh
  have hx : 0 < primeDecay p := Real.rpow_pos_of_pos hp0 _
  have hxle : primeDecay p ≤ (s.decay:ℝ) := by
    apply le_of_pow_le_pow_left₀ (n := 12) (by decide) hd0.le
    have H : (1:ℝ) ≤ (s.decay:ℝ)^12*(s.lower:ℝ)^11 := by exact_mod_cast hdpow
    have H' := H.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hp : (s.lower:ℝ) ≤ p) 11) (by positivity))
    rw [primeDecay,← Real.rpow_mul_natCast hp0.le]; norm_num only [Nat.cast_ofNat,show (-(11/12):ℝ)*12 = -11 by norm_num,Real.rpow_neg hp0.le,Real.rpow_ofNat]
    exact (inv_le_iff_one_le_mul₀ (pow_pos hp0 _)).mpr (by simpa [mul_comm] using H')
  have hxroot : Real.sqrt (primeDecay p) ≤ (s.root:ℝ) := by
    have H : (s.decay:ℝ) ≤ (s.root:ℝ)^2 := by exact_mod_cast hrpow
    nlinarith only [hxle,H,Real.sq_sqrt hx.le,Real.sqrt_nonneg (primeDecay p),hr0]
  have har := rpow_upper_witness (x := 2*(s.decay:ℝ)/(1-s.decay)) (a := 3) (b := 10) (div_nonneg (by positivity : 0 ≤ 2*(s.decay:ℝ)) (by linarith)) hh0 (by decide) (by exact_mod_cast hhpow)
  have hof := rpow_upper_witness (x := 2*(s.root:ℝ)/(1-s.root)) (a := 3) (b := 5) (div_nonneg (by positivity : 0 ≤ 2*(s.root:ℝ)) (by linarith)) hk0 (by decide) (by exact_mod_cast hkpow)
  have H := Real.rpow_le_rpow (div_nonneg (by positivity : 0 ≤ 2*primeDecay p) (by linarith))
    (frac_monotone hxle hd1') (by norm_num : (0:ℝ) ≤ 3/10)
  have J := Real.rpow_le_rpow (div_nonneg (by positivity : 0 ≤ 2*Real.sqrt (primeDecay p)) (by linarith))
    (frac_monotone hxroot hr1') (by norm_num : (0:ℝ) ≤ 3/5)
  norm_num only [Nat.cast_ofNat] at har hof
  refine ⟨hxle,H.trans har,?_⟩
  have J' := J.trans hof
  have hspos : 0 ≤ 1-(s.start:ℝ) := by exact_mod_cast sub_nonneg.mpr ht1
  have ha := rpow_upper_witness (a := 2) (b := 5) hspos (sub_nonneg.mpr hk1'.le) (by decide) (by exact_mod_cast htpow)
  norm_num only [Nat.cast_ofNat] at ha
  have hb := Real.rpow_le_rpow (Real.rpow_nonneg hspos _) (ha.trans (sub_le_sub_left J' 1)) (by norm_num : (0:ℝ) ≤ 5/2)
  rw [← Real.rpow_mul hspos,show (2/5:ℝ)*(5/2)=1 by norm_num,Real.rpow_one] at hb
  norm_num only [show (6/10:ℝ)=3/5 by norm_num]; linarith only [hb]

structure PrimeStep where
  root : ℚ
  next : ℚ
  deriving DecidableEq

def PrimeStep.Valid (s : PrimeStep) (arm T : ℚ) : Prop :=
  let D := 14/10-4/10*T-s.root
  0 ≤ T ∧ 0 ≤ s.root ∧ 0 ≤ s.next ∧ T^2 ≤ s.root^5 ∧ 0 < D ∧ (2*arm)^10 ≤ s.next^3*D^10

instance (s : PrimeStep) (h T : ℚ) : Decidable (s.Valid h T) := by unfold PrimeStep.Valid; dsimp; infer_instance

/-- One step of the reference-level iteration, using a rational root enclosure. -/
theorem PrimeStep.bound {s : PrimeStep} {arm T : ℚ} (hs : s.Valid arm T) {t h : ℝ}
    (ht : t ≤ T) (hh : 0 ≤ h) (hhb : h ≤ arm)
    (refineT : ∀ U, t ≤ U → 0 < 14/10-4/10*U-U^(4/10:ℝ) →
       t ≤ (2*h/(14/10-4/10*U-U^(4/10:ℝ)))^(10/3:ℝ)) : t ≤ s.next := by
  obtain ⟨hT,hr,hn,hp,hD,hcheck⟩ := hs
  let d : ℝ := 14/10-4/10*(T:ℝ)-(s.root:ℝ)
  have hd : 0 < d := by dsimp [d]; simpa only [Rat.cast_sub,Rat.cast_div,Rat.cast_mul,Rat.cast_ofNat,Rat.cast_zero] using (Rat.cast_lt (K := ℝ)).mpr hD
  have hr' := rpow_upper_witness (a := 2) (b := 5) (by exact_mod_cast hT : (0:ℝ) ≤ T) (by exact_mod_cast hr : (0:ℝ) ≤ s.root) (by decide) (by exact_mod_cast hp)
  norm_num only [Nat.cast_ofNat] at hr'
  have hdl : d ≤ 14/10-4/10*(T:ℝ)-(T:ℝ)^(4/10:ℝ) := by
    dsimp [d]; norm_num only [show (4/10:ℝ)=2/5 by norm_num]; linarith only [hr']
  have H := refineT T ht (hd.trans_le hdl)
  have hn' : 0 ≤ (s.next:ℝ) := by exact_mod_cast hn
  have ha : 0 ≤ (arm:ℝ) := hh.trans hhb
  have hb : (2*(arm:ℝ))^10 ≤ (s.next:ℝ)^3*d^10 := by dsimp [d]; simpa only [Rat.cast_sub,Rat.cast_div,Rat.cast_mul,Rat.cast_pow,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hcheck
  have H' := rpow_upper_witness (a := 10) (b := 3) (div_nonneg (by positivity : 0 ≤ 2*(arm:ℝ)) hd.le) hn' (by decide)
    (by rw [div_pow]; exact (div_le_iff₀ (pow_pos hd 10)).mpr hb)
  exact H.trans ((Real.rpow_le_rpow (div_nonneg (by positivity) (hd.trans_le hdl).le)
    (div_le_div₀ (by positivity : 0 ≤ 2*(arm:ℝ)) (mul_le_mul_of_nonneg_left hhb (by norm_num : (0:ℝ) ≤ 2)) hd hdl) (by norm_num)).trans (by simpa using H'))

end LonelyRunner
