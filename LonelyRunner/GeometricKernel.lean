module

public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Nat.Dist
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

namespace LonelyRunner

open Finset

/-- Geometric decay away from the diagonal of the prime-valuation levels. -/
noncomputable def offKernel (q : ℝ) (i j : ℕ) := if i=j then 0 else q^Nat.dist i j

private theorem kernel_nonneg {q : ℝ} (hq : 0 ≤ q) (i j : ℕ) : 0 ≤ offKernel q i j := by
  dsimp [offKernel]; split_ifs <;> positivity

private theorem kernel_comm (q : ℝ) (i j : ℕ) : offKernel q i j = offKernel q j i := by
  simp only [offKernel,Nat.dist_comm i j,eq_comm (a := i) (b := j)]

theorem offKernel_row (S : Finset ℕ) (i : ℕ) {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) :
    (∑ j ∈ S, offKernel q i j) ≤ 2*q/(1-q) := by
  classical
  have H (T : Finset ℕ) (k : ℕ → ℕ) (hk : Set.InjOn k (T:Set ℕ)) :
      (∑ j ∈ T, q^(k j+1)) ≤ q/(1-q) := by
    have H := sum_le_hasSum (T.image k) (fun n _ => pow_nonneg hq n) (hasSum_geometric_of_lt_one hq hq1)
    rw [Finset.sum_image hk] at H
    simpa only [pow_succ,← Finset.sum_mul,div_eq_mul_inv,mul_comm q] using mul_le_mul_of_nonneg_right H hq
  let L := S.filter (· < i)
  let R := S.filter (i < ·)
  have hinjL : Set.InjOn (fun j => i-j-1) (L:Set ℕ) := by
    intro x hx y hy he; dsimp at he; have H := (Finset.mem_filter.mp hx).2; have J := (Finset.mem_filter.mp hy).2; omega
  have hinjR : Set.InjOn (fun j => j-i-1) (R:Set ℕ) := by
    intro x hx y hy he; dsimp at he; have H := (Finset.mem_filter.mp hx).2; have J := (Finset.mem_filter.mp hy).2; omega
  have hL (j : ℕ) (hj : j ∈ L) : q^(i-j-1+1) = q^Nat.dist i j := by
    have := (Finset.mem_filter.mp hj).2; congr 1; dsimp [Nat.dist]; omega
  have hR (j : ℕ) (hj : j ∈ R) : q^(j-i-1+1) = q^Nat.dist i j := by
    have := (Finset.mem_filter.mp hj).2; congr 1; dsimp [Nat.dist]; omega
  have HL := H _ _ hinjL
  have HR := H _ _ hinjR
  rw [Finset.sum_congr rfl hL] at HL; rw [Finset.sum_congr rfl hR] at HR
  have hs : (∑ j ∈ S,offKernel q i j) =
      (∑ j ∈ L,q^Nat.dist i j)+(∑ j ∈ R,q^Nat.dist i j) := by
    dsimp [L,R]; rw [Finset.sum_filter,Finset.sum_filter,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    rcases lt_trichotomy j i with h | h | h
    · simp [offKernel,h,h.not_gt,h.ne']
    · simp [offKernel,h]
    · simp [offKernel,h,h.not_gt,h.ne]
  rw [hs]; exact (add_le_add HL HR).trans_eq (by ring)

/-- Three-factor Hölder for the off-diagonal valuation cells. The parameter `q` is
the decay of each split geometric series. -/
theorem offdiagonal_holder (S : Finset ℕ) (a b : ℕ → ℝ)
    (ha : ∀ i ∈ S, 0 ≤ a i) (hb : ∀ i ∈ S, 0 ≤ b i)
    (hA : ∑ i ∈ S,a i=1) (hB : ∑ i ∈ S,b i=1) {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    (∑ i ∈ S, ∑ j ∈ S, (a i*b j)^(7/10:ℝ)*(offKernel q i j)^(6/10:ℝ)) ≤
      (2*q/(1-q))^(6/10:ℝ) := by
  let K := 2*q/(1-q)
  have hK : 0 < K := div_pos (by positivity) (sub_pos.mpr hq1)
  let F (i j : ℕ) := a i*offKernel q i j/K
  let H (i j : ℕ) := b j*offKernel q i j/K
  have elem (i : ℕ) (hi : i ∈ S) (j : ℕ) (hj : j ∈ S) :
      (a i*b j)^(7/10:ℝ)*(offKernel q i j)^(6/10:ℝ)/K^(6/10:ℝ) ≤
      (3/10)*F i j+(3/10)*H i j+(4/10)*(a i*b j) := by
    have hk := kernel_nonneg hq.le i j
    have h1 := ha i hi; have h2 := hb j hj
    have h3 := Real.geom_mean_le_arith_mean3_weighted (p₁ := F i j) (p₂ := H i j) (p₃ := a i*b j)
      (by norm_num : (0:ℝ) ≤ 3/10) (by norm_num : (0:ℝ) ≤ 3/10) (by norm_num : (0:ℝ) ≤ 4/10)
      (div_nonneg (mul_nonneg h1 hk) hK.le) (div_nonneg (mul_nonneg h2 hk) hK.le) (mul_nonneg h1 h2) (by norm_num)
    apply le_trans _ h3
    apply le_of_eq
    dsimp [F,H]
    simp only [Real.div_rpow (mul_nonneg h1 hk) hK.le,Real.div_rpow (mul_nonneg h2 hk) hK.le,
      Real.mul_rpow h1 hk,Real.mul_rpow h2 hk,Real.mul_rpow h1 h2]
    have hj₁ (x : ℝ) (hx : 0 ≤ x) : x^(7/10:ℝ)=x^(3/10:ℝ)*x^(4/10:ℝ) := by
      rw [← Real.rpow_add' hx (by norm_num)]; norm_num
    have hj₂ (x : ℝ) (hx : 0 ≤ x) : x^(6/10:ℝ)=x^(3/10:ℝ)*x^(3/10:ℝ) := by
      rw [← Real.rpow_add' hx (by norm_num)]; norm_num
    rw [hj₁ _ h1,hj₁ _ h2,hj₂ _ hk,hj₂ _ hK.le]; simp only [div_eq_mul_inv,mul_inv]; ring
  have rows (c : ℕ → ℝ) (hc : ∀ i ∈ S, 0 ≤ c i) (h : ∑ i ∈ S, c i=1) :
      (∑ i ∈ S, ∑ j ∈ S,c i*offKernel q i j/K) ≤ 1 := by
    calc
      _ ≤ ∑ i ∈ S,c i*K/K := by
        apply Finset.sum_le_sum; intro i hi; rw [← Finset.sum_div,← Finset.mul_sum]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (offKernel_row S i hq.le hq1) (hc i hi)) hK.le
      _ = 1 := by simp [hK.ne',h]
  have hF := rows a ha hA
  have hH : (∑ i ∈ S, ∑ j ∈ S,H i j) ≤ 1 := by
    rw [Finset.sum_comm]; simpa only [H,kernel_comm] using rows b hb hB
  have hh := Finset.sum_le_sum (s := S) (fun i hi => Finset.sum_le_sum (s := S) (elem i hi))
  simp only [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.sum_div] at hh
  change (∑ i ∈ S, ∑ j ∈ S, _) ≤ K^(6/10:ℝ)
  apply (div_le_one (Real.rpow_pos_of_pos hK _)).mp
  change (∑ i ∈ S,∑ j ∈ S,F i j) ≤ 1 at hF
  simp only [hB,mul_one,hA] at hh
  linarith only [hh,hF,hH]

end LonelyRunner
