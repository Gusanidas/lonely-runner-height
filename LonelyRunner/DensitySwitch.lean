module

public import LonelyRunner.PrimeIteration
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section

namespace LonelyRunner

/-- An affine upper bound for a convex power only needs to be verified at the endpoints. -/
private theorem interpolate_power {u v z A B H s : ℝ} (hu : 0 ≤ u) (huv : u < v)
    (hz : u ≤ z) (hz' : z ≤ v) (hs : 1 ≤ s) (hH : 0 ≤ H)
    (hleft : H*u^s ≤ A*u-B) (hright : H*v^s ≤ A*v-B) : H*z^s ≤ A*z-B := by
  let a := (v-z)/(v-u)
  let b := (z-u)/(v-u)
  have hd := sub_pos.mpr huv
  have ha : 0 ≤ a := div_nonneg (sub_nonneg.mpr hz') hd.le
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr hz) hd.le
  have hab : a+b=1 := by dsimp [a,b]; field_simp; ring
  have habz : a*u+b*v=z := by dsimp [a,b]; field_simp; ring
  have J := (convexOn_rpow hs).2 hu (hu.trans huv.le) ha hb hab
  simp only [smul_eq_mul,habz] at J
  calc
    _ ≤ H*(a*u^s+b*v^s) := mul_le_mul_of_nonneg_left J hH
    _ = a*(H*u^s)+b*(H*v^s) := by ring
    _ ≤ a*(A*u-B)+b*(A*v-B) := add_le_add (mul_le_mul_of_nonneg_left hleft ha) (mul_le_mul_of_nonneg_left hright hb)
    _ = _ := by linear_combination A*habz-B*hab

/-- Upper bounds for relative and absolute cost in the five consecutive prime bands. -/
def primeCostBands : List (ℚ × ℚ) :=
  [(461748/10^6,26501/10^6),(206474/10^6,4865/10^6),(107766/10^6,1116/10^6),
   (60118/10^6,281/10^6),(143223/10^6,153/10^6)]

noncomputable def discardedEnvelope (z : ℝ) :=
  (primeCostBands.map (fun uv => min ((uv.1:ℝ)*z) (uv.2:ℝ))).sum

private def slopeLoss (u : ℚ) (bands : List (ℚ × ℚ)) :=
  (bands.map (fun v => if v.2 ≤ v.1*u then 0 else v.1)).sum
private def interceptLoss (u : ℚ) (bands : List (ℚ × ℚ)) :=
  (bands.map (fun v => if v.2 ≤ v.1*u then v.2 else 0)).sum

private theorem envelope_line (u : ℚ) (bs : List (ℚ × ℚ)) (z : ℝ) :
    (bs.map (fun uv => min ((uv.1:ℝ)*z) (uv.2:ℝ))).sum ≤ (slopeLoss u bs:ℝ)*z+(interceptLoss u bs:ℝ) := by
  induction bs with
  | nil => simp [slopeLoss,interceptLoss]
  | cons v bs ih =>
    simp only [List.map_cons,List.sum_cons]
    by_cases h : v.2 ≤ v.1*u
    · have H := add_le_add (min_le_right ((v.1:ℝ)*z) (v.2:ℝ)) ih
      simpa [slopeLoss,interceptLoss,h,add_assoc,add_comm,add_left_comm] using H
    · have H := add_le_add (min_le_left ((v.1:ℝ)*z) (v.2:ℝ)) ih
      simpa [slopeLoss,interceptLoss,h,add_mul,add_assoc] using H

private def endpointCheck (a b H z : ℚ) (n d : ℕ) : Prop :=
  0 ≤ a*z-b ∧ H^d*z^n ≤ (a*z-b)^d
private instance (a b H z : ℚ) (n d : ℕ) : Decidable (endpointCheck a b H z n d) := by unfold endpointCheck; infer_instance

private theorem endpoint_sound {a b H z : ℚ} {n d : ℕ} (hz : 0 ≤ z) (hd : 0 < d) (he : endpointCheck a b H z n d) :
    (H:ℝ)*(z:ℝ)^((n:ℝ)/d) ≤ (a:ℝ)*(z:ℝ)-(b:ℝ) := by
  have hz' : (0:ℝ) ≤ z := by exact_mod_cast hz
  have hpos : (0:ℝ) ≤ (a:ℝ)*z-b := by exact_mod_cast he.1
  apply le_of_pow_le_pow_left₀ (n := d) hd.ne' hpos
  rw [mul_pow,← Real.rpow_mul_natCast hz',div_mul_cancel₀ _ (by exact_mod_cast hd.ne'),Real.rpow_natCast]
  exact_mod_cast he.2

private def intervalCheck (ε H u v : ℚ) (n d : ℕ) : Prop :=
  let a := 1-ε-slopeLoss u primeCostBands
  let b := interceptLoss u primeCostBands
  0 ≤ u ∧ u < v ∧ endpointCheck a b H u n d ∧ endpointCheck a b H v n d

private instance (ε H u v : ℚ) (n d : ℕ) : Decidable (intervalCheck ε H u v n d) := by
  unfold intervalCheck; dsimp; infer_instance

private theorem interval_sound {ε H u v : ℚ} {n d : ℕ} (h : intervalCheck ε H u v n d)
    (hd : 0 < d) (hs : 1 ≤ (n:ℝ)/d) (hH : 0 ≤ H) {z : ℝ} (hz : (u:ℝ) ≤ z) (hz' : z ≤ v) :
    (H:ℝ)*z^((n:ℝ)/d) ≤ (1-(ε:ℝ))*z-discardedEnvelope z := by
  obtain ⟨hu,huv,hl,hr⟩ := h
  have H := interpolate_power (by exact_mod_cast hu) (by exact_mod_cast huv) hz hz' hs (by exact_mod_cast hH)
    (endpoint_sound hu hd hl) (endpoint_sound (hu.trans huv.le) hd hr)
  have J := envelope_line u primeCostBands z
  change _ ≤ (1-(ε:ℝ))*z-(primeCostBands.map _).sum
  push_cast at H
  linarith only [H,J]

theorem density_switch_primary {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    (951664/10^6:ℝ)*z^(20/11:ℝ) ≤ (1-(1/65:ℝ))*z-discardedEnvelope z := by
  have h (u v : ℚ) (hc : intervalCheck (1/65) (951664/10^6) u v 20 11) (hl : (u:ℝ) ≤ z) (hr : z ≤ v) :=
    interval_sound hc (by decide) (by norm_num) (by norm_num) hl hr
  by_cases h1 : z ≤ ((153/143223:ℚ):ℝ)
  · simpa only [Rat.cast_div,Rat.cast_ofNat,Nat.cast_ofNat,Rat.cast_pow,Rat.cast_zero,Rat.cast_one] using h (0) (153/143223) (by decide +kernel) (by simpa using hz) h1
  by_cases h2 : z ≤ ((281/60118:ℚ):ℝ)
  · simpa only [Rat.cast_div,Rat.cast_ofNat,Nat.cast_ofNat,Rat.cast_pow,Rat.cast_zero,Rat.cast_one] using h (153/143223) (281/60118) (by decide +kernel) (le_of_not_ge h1) h2
  by_cases h3 : z ≤ ((1116/107766:ℚ):ℝ)
  · simpa only [Rat.cast_div,Rat.cast_ofNat,Nat.cast_ofNat,Rat.cast_pow,Rat.cast_zero,Rat.cast_one] using h (281/60118) (1116/107766) (by decide +kernel) (le_of_not_ge h2) h3
  by_cases h4 : z ≤ ((4865/206474:ℚ):ℝ)
  · simpa only [Rat.cast_div,Rat.cast_ofNat,Nat.cast_ofNat,Rat.cast_pow,Rat.cast_zero,Rat.cast_one] using h (1116/107766) (4865/206474) (by decide +kernel) (le_of_not_ge h3) h4
  by_cases h5 : z ≤ ((26501/461748:ℚ):ℝ)
  · simpa only [Rat.cast_div,Rat.cast_ofNat,Nat.cast_ofNat,Rat.cast_pow,Rat.cast_zero,Rat.cast_one] using h (4865/206474) (26501/461748) (by decide +kernel) (le_of_not_ge h4) h5
  simpa only [Rat.cast_div,Rat.cast_ofNat,Nat.cast_ofNat,Rat.cast_pow,Rat.cast_zero,Rat.cast_one] using h (26501/461748) (1) (by decide +kernel) (le_of_not_ge h5) (by simpa using hz1)

theorem density_switch_preliminary {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    (967049/10^6:ℝ)*z^(39/22:ℝ) ≤ (1-(0:ℝ))*z-discardedEnvelope z := by
  have h (u v : ℚ) (hc : intervalCheck (0) (967049/10^6) u v 39 22) (hl : (u:ℝ) ≤ z) (hr : z ≤ v) :=
    interval_sound hc (by decide) (by norm_num) (by norm_num) hl hr
  by_cases h1 : z ≤ ((153/143223:ℚ):ℝ)
  · simpa only [Rat.cast_div,Rat.cast_ofNat,Nat.cast_ofNat,Rat.cast_pow,Rat.cast_zero,Rat.cast_one] using h (0) (153/143223) (by decide +kernel) (by simpa using hz) h1
  by_cases h2 : z ≤ ((281/60118:ℚ):ℝ)
  · simpa only [Rat.cast_div,Rat.cast_ofNat,Nat.cast_ofNat,Rat.cast_pow,Rat.cast_zero,Rat.cast_one] using h (153/143223) (281/60118) (by decide +kernel) (le_of_not_ge h1) h2
  by_cases h3 : z ≤ ((1116/107766:ℚ):ℝ)
  · simpa only [Rat.cast_div,Rat.cast_ofNat,Nat.cast_ofNat,Rat.cast_pow,Rat.cast_zero,Rat.cast_one] using h (281/60118) (1116/107766) (by decide +kernel) (le_of_not_ge h2) h3
  by_cases h4 : z ≤ ((4865/206474:ℚ):ℝ)
  · simpa only [Rat.cast_div,Rat.cast_ofNat,Nat.cast_ofNat,Rat.cast_pow,Rat.cast_zero,Rat.cast_one] using h (1116/107766) (4865/206474) (by decide +kernel) (le_of_not_ge h3) h4
  by_cases h5 : z ≤ ((26501/461748:ℚ):ℝ)
  · simpa only [Rat.cast_div,Rat.cast_ofNat,Nat.cast_ofNat,Rat.cast_pow,Rat.cast_zero,Rat.cast_one] using h (4865/206474) (26501/461748) (by decide +kernel) (le_of_not_ge h4) h5
  simpa only [Rat.cast_div,Rat.cast_ofNat,Nat.cast_ofNat,Rat.cast_pow,Rat.cast_zero,Rat.cast_one] using h (26501/461748) (1) (by decide +kernel) (le_of_not_ge h5) (by simpa using hz1)

end LonelyRunner
