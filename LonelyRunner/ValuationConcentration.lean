module

public import LonelyRunner.GeometricKernel
public import LonelyRunner.ConcentrationScalar
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow

@[expose] public section

namespace LonelyRunner

open Finset

private theorem law_le_one (S : Finset ℕ) (a : ℕ → ℝ) (ha : ∀ i ∈ S, 0 ≤ a i) (hA : ∑ i ∈ S,a i=1)
    {i : ℕ} (hi : i ∈ S) : a i ≤ 1 := (Finset.single_le_sum ha hi).trans_eq hA

private theorem kernel_pow {x : ℝ} (hx : 0 ≤ x) {i j : ℕ} (h : i ≠ j) :
    (x^(3/10:ℝ))^Nat.dist i j = (offKernel (Real.sqrt x) i j)^(6/10:ℝ) := by
  rw [offKernel,ite_eq_right h,Real.sqrt_eq_rpow,← Real.rpow_natCast_mul (Real.rpow_nonneg hx _),
    ← Real.rpow_mul hx,← Real.rpow_mul_natCast hx]
  congr 1; ring

/-- At the level maximizing the product of the vertex masses, the two tails have a first
bound that depends only on the decay parameter. -/
theorem valuation_seed (S : Finset ℕ) (a b : ℕ → ℝ) (m : ℕ → ℕ → ℝ)
    (ha : ∀ i ∈ S, 0 ≤ a i) (hb : ∀ i ∈ S, 0 ≤ b i)
    (hA : ∑ i ∈ S,a i=1) (hB : ∑ i ∈ S,b i=1) (hM : ∑ i ∈ S, ∑ j ∈ S, m i j=1)
    {x : ℝ} (hx : 0 < x) (hx1 : x < 1)
    (hm : ∀ i ∈ S, ∀ j ∈ S, m i j ≤ (a i*b j)^(7/10:ℝ)*(x^(3/10:ℝ))^Nat.dist i j)
    (k : ℕ) (hk : k ∈ S) (hmax : ∀ i ∈ S, a i*b i ≤ a k*b k) :
    1 ≤ ((a k+b k)/2)^(4/10:ℝ) + (2*Real.sqrt x/(1-Real.sqrt x))^(6/10:ℝ) := by
  have hoff := offdiagonal_holder S a b ha hb hA hB (Real.sqrt_pos.mpr hx) (by nlinarith only [Real.sq_sqrt hx.le,hx1,Real.sqrt_nonneg x])
  have ham (i : ℕ) (hi : i ∈ S) : Real.sqrt (a i*b i) ≤ (a i+b i)/2 := by
    have H := Real.geom_mean_le_arith_mean2_weighted (p₁ := a i) (p₂ := b i) (by norm_num : (0:ℝ) ≤ 1/2)
      (by norm_num : (0:ℝ) ≤ 1/2) (ha i hi) (hb i hi) (by norm_num)
    rw [Real.sqrt_mul (ha i hi),Real.sqrt_eq_rpow,Real.sqrt_eq_rpow]; linarith
  have hdiag (i : ℕ) (hi : i ∈ S) : (a i*b i)^(7/10:ℝ) ≤ ((a k+b k)/2)^(4/10:ℝ)*((a i+b i)/2) := by
    have hpos := mul_nonneg (ha i hi) (hb i hi)
    have hcmp := (Real.sqrt_le_sqrt (hmax i hi)).trans (ham k hk)
    have hmono := Real.rpow_le_rpow (Real.sqrt_nonneg _) hcmp (by norm_num : (0:ℝ) ≤ 4/10)
    have hsplit : (a i*b i)^(7/10:ℝ) = (Real.sqrt (a i*b i))^(4/10:ℝ)*Real.sqrt (a i*b i) := by
      rw [Real.sqrt_eq_rpow,← Real.rpow_mul hpos,← Real.rpow_add' hpos (by norm_num)]; norm_num
    rw [hsplit]; exact mul_le_mul hmono (ham i hi) (Real.sqrt_nonneg _) (Real.rpow_nonneg (div_nonneg (add_nonneg (ha k hk) (hb k hk)) (by norm_num)) _)
  let F (i j : ℕ) := (a i*b j)^(7/10:ℝ)*(offKernel (Real.sqrt x) i j)^(6/10:ℝ)
  let D (i j : ℕ) := if i=j then ((a k+b k)/2)^(4/10:ℝ)*((a i+b i)/2) else 0
  have hrow (i : ℕ) (hi : i ∈ S) (j : ℕ) (hj : j ∈ S) : m i j ≤ D i j+F i j := by
    by_cases h : i=j
    · subst j
      simpa [D,F,offKernel,Real.zero_rpow (by norm_num : (6/10:ℝ) ≠ 0)] using (by simpa using (hm i hi i hi) : m i i ≤ (a i*b i)^(7/10:ℝ)) |>.trans (hdiag i hi)
    · simpa [D,F,h,kernel_pow hx.le h] using hm i hi j hj
  have HH := Finset.sum_le_sum (s := S) (fun i hi => Finset.sum_le_sum (s := S) (hrow i hi))
  simp only [Finset.sum_add_distrib] at HH
  have HD : (∑ i ∈ S, ∑ j ∈ S, D i j)=((a k+b k)/2)^(4/10:ℝ) := by
    have hrow (i : ℕ) (hi : i ∈ S) : (∑ j ∈ S, D i j)=((a k+b k)/2)^(4/10:ℝ)*((a i+b i)/2) := by simp [D,hi]
    rw [Finset.sum_congr rfl hrow,← Finset.mul_sum,← Finset.sum_div,Finset.sum_add_distrib,hA,hB]; ring
  rw [hM,HD] at HH
  exact HH.trans (add_le_add_right hoff _)

/-- Hölder on one arm of the valuation matrix, with its exact geometric-series constant. -/
theorem valuation_arm (T : Finset ℕ) (b : ℕ → ℝ) (i : ℕ) (hb : ∀ j ∈ T, 0 ≤ b j)
    {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) :
    (∑ j ∈ T,(offKernel x i j)^(3/10:ℝ)*(b j)^(7/10:ℝ)) ≤
      (2*x/(1-x))^(3/10:ℝ)*(∑ j ∈ T, b j)^(7/10:ℝ) := by
  have hk (j : ℕ) : 0 ≤ offKernel x i j := by dsimp [offKernel]; split_ifs <;> positivity
  have H := Real.inner_le_Lp_mul_Lq_of_nonneg T
    (f := fun j => (offKernel x i j)^(3/10:ℝ)) (g := fun j => (b j)^(7/10:ℝ))
    (p := 10/3) (q := 10/7) (Real.holderConjugate_iff.mpr (by norm_num))
    (fun j _ => Real.rpow_nonneg (hk j) _) (fun j hj => Real.rpow_nonneg (hb j hj) _)
  have f (j : ℕ) : ((offKernel x i j)^(3/10:ℝ))^(10/3:ℝ)=offKernel x i j := by
    rw [← Real.rpow_mul (hk j)]; norm_num
  have g (j : ℕ) (hj : j ∈ T) : ((b j)^(7/10:ℝ))^(10/7:ℝ)=b j := by rw [← Real.rpow_mul (hb j hj)]; norm_num
  rw [Finset.sum_congr rfl (fun j _ => f j),Finset.sum_congr rfl g] at H
  norm_num only [show (1/(10/3):ℝ)=3/10 by norm_num,show (1/(10/7):ℝ)=7/10 by norm_num] at H
  exact H.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (Finset.sum_nonneg fun j _ => hk j)
    (offKernel_row T i hx hx1) (by norm_num)) (Real.rpow_nonneg (Finset.sum_nonneg hb) _))

private theorem arm_bound (S : Finset ℕ) {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1)
    (a b : ℕ → ℝ) (m : ℕ → ℕ → ℝ) (ha : ∀ i ∈ S, 0 ≤ a i) (hb : ∀ i ∈ S, 0 ≤ b i)
    (hB : ∑ i ∈ S,b i=1)
    (hm : ∀ i ∈ S, ∀ j ∈ S, m i j ≤ (a i*b j)^(7/10:ℝ)*(x^(3/10:ℝ))^Nat.dist i j)
    (k : ℕ) (hk : k ∈ S) :
    (∑ j ∈ S.erase k, m k j) ≤ (2*x/(1-x))^(3/10:ℝ)*(a k*(1-b k))^(7/10:ℝ) := by
  let T := S.erase k
  have H := valuation_arm T b k (fun j hj => hb j (Finset.mem_of_mem_erase hj)) hx hx1
  have ht : (∑ j ∈ T,b j) = 1-b k := by
    have := Finset.sum_erase_add (s := S) b hk; linarith only [this,hB]
  rw [ht] at H
  have hcase (j : ℕ) (hj : j ∈ T) : m k j ≤ (a k)^(7/10:ℝ)*((offKernel x k j)^(3/10:ℝ)*(b j)^(7/10:ℝ)) := by
    have hne := (Finset.mem_erase.mp hj).1
    have hb' := hb j (Finset.mem_of_mem_erase hj)
    apply (hm k hk j (Finset.mem_of_mem_erase hj)).trans_eq
    rw [offKernel,ite_eq_right hne.symm,Real.mul_rpow (ha k hk) hb',
      ← Real.rpow_natCast_mul hx,← Real.rpow_mul_natCast hx,mul_comm (3/10:ℝ) (Nat.dist k j)]
    ring
  calc
    _ ≤ _ := Finset.sum_le_sum hcase
    _ = (a k)^(7/10:ℝ)*(∑ j ∈ T, (offKernel x k j)^(3/10:ℝ)*(b j)^(7/10:ℝ)) := (Finset.mul_sum ..).symm
    _ ≤ _ := (mul_le_mul_of_nonneg_left H (Real.rpow_nonneg (ha k hk) _)).trans_eq (by
      rw [Real.mul_rpow (ha k hk) (sub_nonneg.mpr (law_le_one S b hb hB hk))]; ring)

/-- The arm bounds and the free outside-rectangle bound imply the symmetric four-cell inequality. -/
theorem valuation_four_cells (S : Finset ℕ) (a b : ℕ → ℝ) (m : ℕ → ℕ → ℝ)
    (ha : ∀ i ∈ S, 0 ≤ a i) (hb : ∀ i ∈ S, 0 ≤ b i)
    (hA : ∑ i ∈ S,a i=1) (hB : ∑ i ∈ S,b i=1) (hM : ∑ i ∈ S, ∑ j ∈ S,m i j=1)
    {x : ℝ} (hx : 0 ≤ x) (hx1 : x < 1) (hh : (2*x/(1-x))^(3/10:ℝ) ≤ 1)
    (hm : ∀ i ∈ S, ∀ j ∈ S, m i j ≤ (a i*b j)^(7/10:ℝ)*(x^(3/10:ℝ))^Nat.dist i j)
    (k : ℕ) (hk : k ∈ S)
    (hout : (∑ i ∈ S.erase k,∑ j ∈ S.erase k,m i j) ≤ ((1-a k)*(1-b k))^(7/10:ℝ)) :
    let t := 1-(a k+b k)/2
    1 ≤ (1-t)^(14/10:ℝ)+2*(2*x/(1-x))^(3/10:ℝ)*(t*(1-t))^(7/10:ℝ)+t^(14/10:ℝ) := by
  let t := 1-(a k+b k)/2
  let u := (a k-b k)/2
  let h := (2*x/(1-x))^(3/10:ℝ)
  let T := S.erase k
  have hak := ha k hk; have hbk := hb k hk
  have ha1 := law_le_one S a ha hA hk; have hb1 := law_le_one S b hb hB hk
  have h0 : 0 ≤ h := Real.rpow_nonneg (div_nonneg (by positivity) (sub_nonneg.mpr hx1.le)) _
  have ht : 0 ≤ t := by dsimp [t]; linarith
  have ht1 : 0 ≤ 1-t := by dsimp [t]; linarith
  have hc : a k*b k = (1-t)^2-u^2 := by dsimp [t,u]; ring
  have ho : (1-a k)*(1-b k)=t^2-u^2 := by dsimp [t,u]; ring
  have hv : (1/2)*(a k*(1-b k))+(1/2)*(b k*(1-a k))=(1-t)*t+u^2 := by dsimp [t,u]; ring
  have cent := hm k hk k hk
  simp only [Nat.dist_self,pow_zero,mul_one] at cent
  have A := arm_bound S hx hx1 a b m ha hb hB hm k hk
  have B := arm_bound S hx hx1 b a (fun i j => m j i) hb ha hA
    (fun i hi j hj => by simpa only [mul_comm (a j),Nat.dist_comm j i] using hm j hj i hi) k hk
  have hac : 0 ≤ a k*(1-b k) := mul_nonneg hak (sub_nonneg.mpr hb1)
  have hbc : 0 ≤ b k*(1-a k) := mul_nonneg hbk (sub_nonneg.mpr ha1)
  have HA := (Real.concaveOn_rpow (by norm_num : (0:ℝ) ≤ 7/10) (by norm_num)).2 hac hbc
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  simp only [smul_eq_mul,hv] at HA
  have hbalance := balanced_cell_sum ht1 ht (sq_nonneg u)
    (by linarith only [hc,mul_nonneg hak hbk]) (by linarith only [ho,mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hb1)]) h0 hh
  have hsplit : 1 = m k k+(∑ j ∈ T,m k j)+(∑ i ∈ T,m i k)+(∑ i ∈ T,∑ j ∈ T,m i j) := by
    rw [← hM,← Finset.sum_erase_add (s := S) (fun i => ∑ j ∈ S,m i j) hk]
    have he (i : ℕ) : (∑ j ∈ S,m i j) = (∑ j ∈ T,m i j)+m i k := (Finset.sum_erase_add _ _ hk).symm
    simp_rw [he,Finset.sum_add_distrib]; dsimp [T]; ring
  rw [hc] at cent; rw [ho] at hout
  change _ ≤ h*_ at A B
  have hm' : 1 ≤ ((1-t)^2-u^2)^(7/10:ℝ)+2*h*((1-t)*t+u^2)^(7/10:ℝ)+(t^2-u^2)^(7/10:ℝ) := by
    change 1 = m k k+(∑ j ∈ S.erase k,m k j)+(∑ i ∈ S.erase k,m i k)+(∑ i ∈ S.erase k,∑ j ∈ S.erase k,m i j) at hsplit
    nlinarith only [hsplit,cent,A,B,hout,mul_le_mul_of_nonneg_left HA h0]
  have hfin := hm'.trans hbalance
  rw [← Real.rpow_natCast_mul ht1,← Real.rpow_natCast_mul ht] at hfin
  norm_num only [Nat.cast_ofNat,show (2:ℝ)*(7/10)=14/10 by norm_num] at hfin
  change 1 ≤ (1-t)^(14/10:ℝ)+2*h*(t*(1-t))^(7/10:ℝ)+t^(14/10:ℝ)
  norm_num only [show (14/10:ℝ)=7/5 by norm_num]
  simpa only [mul_comm (1-t) t] using hfin

end LonelyRunner
