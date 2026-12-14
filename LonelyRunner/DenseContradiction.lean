module

public import LonelyRunner.DensitySwitch

@[expose] public section

namespace LonelyRunner

set_option maxRecDepth 4096

private theorem envelope_relative {z : ℝ} (hz : 0 ≤ z) : discardedEnvelope z ≤ (981/1000)*z := by
  let f (v : ℚ × ℚ) := min ((v.1:ℝ)*z) (v.2:ℝ)
  have H (bs : List (ℚ × ℚ)) : (bs.map f).sum ≤ (((bs.map Prod.fst).sum:ℚ):ℝ)*z := by
    induction bs with
    | nil => simp
    | cons v bs ih =>
      simp only [List.map_cons,List.sum_cons,Rat.cast_add,add_mul]
      exact add_le_add (min_le_left _ _) ih
  have hn : (primeCostBands.map Prod.fst).sum ≤ (981/1000:ℚ) := by decide +kernel
  apply (H _).trans
  apply mul_le_mul_of_nonneg_right _ hz
  simpa only [Rat.cast_div,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hn

/-- If the initial graph beats the envelope, the preliminary operator estimate gives
enough vertices and edges to pay for every excluded rough unit. -/
theorem unit_deletion_budget {a b n ρ c : ℝ} (hn : (2:ℝ)^116 ≤ n) (ha : 0 < a) (hb : 0 < b)
    (han : a ≤ n) (hbn : b ≤ n) (hρ : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hquality : c < (951664/10^6)*ρ^(20/11:ℝ)*(a*b/n^2)^(1/22:ℝ))
    (hpre : (31/1000)*(ρ-discardedEnvelope ρ) ≤ c) :
    a+b < (1/65)*ρ*a*b := by
  have hn0 : 0 < n := (by norm_num : (0:ℝ) < 2^116).trans_le hn
  let z := a*b/n^2
  have hz : 0 < z := by dsimp [z]; positivity
  have hz1 : z ≤ 1 := (div_le_one (sq_pos_of_pos hn0)).mpr (by simpa [sq] using mul_le_mul han hbn hb.le hn0.le)
  let H : ℝ := 951664/10^6
  let J : ℝ := 967049/10^6
  let K : ℝ := 31/1000
  have hH : 0 < H := by norm_num [H]
  have hJ : 0 < J := by norm_num [J]
  have hK : 0 < K := by norm_num [K]
  have hbase := density_switch_preliminary hρ.le hρ1
  change c < H*ρ^(20/11:ℝ)*z^(1/22:ℝ) at hquality
  change K*(ρ-discardedEnvelope ρ) ≤ c at hpre
  have hlow : J*ρ^(39/22:ℝ) ≤ ρ-discardedEnvelope ρ := by simpa [J] using hbase
  have hcmp := ((mul_le_mul_of_nonneg_left hlow hK.le).trans hpre).trans_lt hquality
  have hsplit : ρ^(20/11:ℝ)=ρ^(39/22:ℝ)*ρ^(1/22:ℝ) := by rw [← Real.rpow_add hρ]; norm_num
  have hres : K*J/H < (ρ*z)^(1/22:ℝ) := by
    rw [Real.mul_rpow hρ.le hz.le]
    apply (div_lt_iff₀ hH).mpr
    apply (lt_of_mul_lt_mul_left (a := ρ^(39/22:ℝ)) _ (Real.rpow_nonneg hρ.le _))
    rw [hsplit] at hcmp
    nlinarith only [hcmp]
  have hmin := pow_lt_pow_left₀ (n := 22) hres (by positivity : 0 ≤ K*J/H) (by decide)
  rw [← Real.rpow_mul_natCast (mul_nonneg hρ.le hz.le),show (1/22:ℝ)*(22:ℕ)=1 by norm_num,Real.rpow_one] at hmin
  have hrel := envelope_relative hρ.le
  have hzpow := Real.rpow_le_one hz.le hz1 (by norm_num : (0:ℝ) ≤ 1/22)
  have Hcomp : K*((1-981/1000)*ρ) < H*ρ^(20/11:ℝ) := by
    apply ((mul_le_mul_of_nonneg_left (by linarith only [hrel] : (1-981/1000)*ρ ≤ ρ-discardedEnvelope ρ) hK.le).trans hpre).trans_lt
    exact hquality.trans_le (mul_le_of_le_one_right (mul_nonneg hH.le (Real.rpow_nonneg hρ.le _)) hzpow)
  have hρmin : (1:ℝ)/2^24 < ρ := by
    by_contra! h
    have H' := Real.rpow_le_rpow hρ.le h (by norm_num : (0:ℝ) ≤ 9/11)
    have H'' : ((1:ℝ)/2^24)^(9/11:ℝ) ≤ 1/10000 := by
      exact rpow_upper_witness (a := 9) (b := 11) (by norm_num) (by norm_num) (by decide) (by norm_num)
    have Hg := H'.trans H''
    rw [show (20/11:ℝ)=9/11+1 by norm_num,Real.rpow_add_one hρ.ne'] at Hcomp
    dsimp [K,H] at Hcomp
    nlinarith only [Hcomp,mul_le_mul_of_nonneg_right Hg hρ.le,hρ]
  have cpos : 0 < (K*J/H)^22 := by positivity
  have H₁ : 1/(n*(ρ*z)) ≤ 1/((2:ℝ)^116*(K*J/H)^22) :=
    one_div_le_one_div_of_le (mul_pos (by positivity) cpos) (mul_le_mul hn hmin.le cpos.le hn0.le)
  have H₂ : 1/(n*ρ) ≤ 1/((2:ℝ)^116*(1/2^24)) :=
    one_div_le_one_div_of_le (by positivity) (mul_le_mul hn hρmin.le (by positivity) hn0.le)
  have Hnum : 1/((2:ℝ)^116*(K*J/H)^22)+1/((2:ℝ)^116*(1/2^24)) < 1/65 := by norm_num [K,J,H]
  have Hbudget := (add_le_add H₁ H₂).trans_lt Hnum
  have hcard : (a+b)/(ρ*a*b) ≤ 1/(n*(ρ*z))+1/(n*ρ) := by
    dsimp [z]; field_simp [ha.ne',hb.ne',hρ.ne',hn0.ne']
    nlinarith only [mul_nonneg (sub_nonneg.mpr han) (sub_nonneg.mpr hbn)]
  exact (div_lt_iff₀ (mul_pos (mul_pos hρ ha) hb)).mp (hcard.trans_lt Hbudget) |>.trans_eq (by ring)

/-- The final Schur estimate contradicts the strict quality once its unit cost is covered. -/
theorem final_density_contradiction {ρ z c : ℝ} (hρ : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (hquality : c < (951664/10^6)*ρ^(20/11:ℝ)*z^(1/22:ℝ))
    (hop : (1-1/65)*ρ-discardedEnvelope ρ ≤ c) : False := by
  have hc := (density_switch_primary hρ hρ1).trans hop
  exact hquality.not_ge (le_trans (mul_le_of_le_one_right (mul_nonneg (by norm_num) (Real.rpow_nonneg hρ _))
    (Real.rpow_le_one hz hz1 (by norm_num))) hc)

end LonelyRunner
