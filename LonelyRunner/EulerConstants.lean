module

public import LonelyRunner.SmoothRemainders
public import LonelyRunner.PrimeProducts

@[expose] public section

namespace LonelyRunner

open Finset

abbrev smallPrimes := smallPrimeTable.toFinset
abbrev SmallPrime := ↥smallPrimes

private def lowerWeight (p : ℕ) : ℚ := (Nat.sqrt (10^20/p):ℚ)/10^10
private def upperWeight (p : ℕ) : ℚ := ((Nat.sqrt (10^20/p):ℚ)+1)/10^10

set_option maxHeartbeats 0 in
private theorem rootChecks : ∀ p : SmallPrime,
    0 ≤ lowerWeight p ∧ 0 ≤ upperWeight p ∧ upperWeight p < 1 ∧
    (p.val:ℚ)*(lowerWeight p)^2 ≤ 1 ∧ 1 ≤ (p.val:ℚ)*(upperWeight p)^2 := by decide +kernel

private theorem w_bounds (p : SmallPrime) :
    0 ≤ (lowerWeight p:ℝ) ∧ (lowerWeight p:ℝ) ≤ smoothWeight p ∧ smoothWeight p ≤ (upperWeight p:ℝ) ∧ (upperWeight p:ℝ)<1 := by
  obtain ⟨hl,hu,hu1,hlo,hhi⟩ := rootChecks p
  have hp := (mem_smallPrimeTable.mp (List.mem_toFinset.mp p.property)).2
  have hp0 : 0 < (p.val:ℝ) := by exact_mod_cast hp.pos
  have hs := Real.sqrt_pos.mpr hp0
  have hL : 0 ≤ (lowerWeight p:ℝ) := by exact_mod_cast hl
  have hU : 0 ≤ (upperWeight p:ℝ) := by exact_mod_cast hu
  have JL : (p.val:ℝ)*(lowerWeight p:ℝ)^2 ≤ 1 := by exact_mod_cast hlo
  have JU : 1 ≤ (p.val:ℝ)*(upperWeight p:ℝ)^2 := by exact_mod_cast hhi
  have hmul : (p.val:ℝ)*(smoothWeight p)^2=1 := by
    unfold smoothWeight; rw [inv_pow,Real.sq_sqrt hp0.le,mul_inv_cancel₀ hp0.ne']
  have hnon : 0 ≤ smoothWeight p := inv_nonneg.mpr (Real.sqrt_nonneg _)
  exact ⟨hL,(sq_le_sq₀ hL hnon).mp ((mul_le_mul_iff_right₀ hp0).mp (JL.trans_eq hmul.symm)),
    (sq_le_sq₀ hnon hU).mp ((mul_le_mul_iff_right₀ hp0).mp (hmul.le.trans JU)),by exact_mod_cast hu1⟩

private def signedWitness : ℚ :=
  (∏ p : SmallPrime,(1+upperWeight p)/(1-upperWeight p))*
    ∑ p : SmallPrime,∏ q : SmallPrime,if q ≤ p then (1+lowerWeight q)⁻¹ else 1
private def singleWitness : ℚ :=
  (∏ p : SmallPrime,1/(1-upperWeight p))*
    ∑ p : SmallPrime,∏ q : SmallPrime,if q < p then 1-lowerWeight q else 1

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem signed_ok : signedWitness ≤ 4285100000000 := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem single_ok : singleWitness ≤ 8129930 := by decide +kernel

theorem signed_euler_constant :
    (∏ p : SmallPrime,(1+smoothWeight p)/(1-smoothWeight p))*
    (∑ p : SmallPrime,∏ q : SmallPrime,if q ≤ p then (1+smoothWeight q)⁻¹ else 1) ≤ 4285100000000 := by
  have h0 (p : SmallPrime) := (w_bounds p).1.trans (w_bounds p).2.1
  have h1 (p : SmallPrime) := (w_bounds p).2.2.1.trans_lt (w_bounds p).2.2.2
  apply le_trans _ (show (signedWitness:ℝ) ≤ 4285100000000 by exact_mod_cast signed_ok)
  simp only [signedWitness,Rat.cast_mul,Rat.cast_sum,Rat.cast_prod,Rat.cast_div,Rat.cast_add,Rat.cast_sub,Rat.cast_one,Rat.cast_inv,apply_ite]
  apply mul_le_mul
  · apply Finset.prod_le_prod₀
    · intro p _; exact div_nonneg (by linarith [h0 p]) (sub_nonneg.mpr (h1 p).le)
    · intro p _; exact div_le_div₀ (by linarith [h0 p,(w_bounds p).2.2.1]) (by linarith [(w_bounds p).2.2.1])
        (sub_pos.mpr (w_bounds p).2.2.2) (by linarith [(w_bounds p).2.2.1])
  · apply Finset.sum_le_sum; intro p _; apply Finset.prod_le_prod₀
    · intro q _; split_ifs <;> first | exact zero_le_one | exact inv_nonneg.mpr (by linarith [h0 q])
    · intro q _; split_ifs <;> try rfl
      exact inv_anti₀ (by linarith [(w_bounds q).1]) (by linarith [(w_bounds q).2.1])
  · apply Finset.sum_nonneg; intro p _; apply Finset.prod_nonneg; intro q _
    split_ifs <;> first | exact zero_le_one | exact inv_nonneg.mpr (by linarith [h0 q])
  · apply Finset.prod_nonneg; intro p _
    exact div_nonneg (by linarith [h0 p,(w_bounds p).2.2.1]) (sub_nonneg.mpr (w_bounds p).2.2.2.le)

theorem one_sided_euler_constant :
    (∏ p : SmallPrime,1/(1-smoothWeight p))*
    (∑ p : SmallPrime,∏ q : SmallPrime,if q < p then 1-smoothWeight q else 1) ≤ 8129930 := by
  have h1 (p : SmallPrime) := (w_bounds p).2.2.1.trans_lt (w_bounds p).2.2.2
  apply le_trans _ (show (singleWitness:ℝ) ≤ 8129930 by exact_mod_cast single_ok)
  simp only [singleWitness,Rat.cast_mul,Rat.cast_sum,Rat.cast_prod,Rat.cast_div,Rat.cast_sub,Rat.cast_one,apply_ite]
  apply mul_le_mul
  · apply Finset.prod_le_prod₀
    · intro p _; exact div_nonneg zero_le_one (sub_nonneg.mpr (h1 p).le)
    · intro p _; exact one_div_le_one_div_of_le (sub_pos.mpr (w_bounds p).2.2.2) (by linarith [(w_bounds p).2.2.1])
  · apply Finset.sum_le_sum; intro p _; apply Finset.prod_le_prod₀
    · intro q _; split_ifs <;> first | exact zero_le_one | exact sub_nonneg.mpr (h1 q).le
    · intro q _; split_ifs <;> first | rfl | linarith [(w_bounds q).2.1]
  · apply Finset.sum_nonneg; intro p _; apply Finset.prod_nonneg; intro q _
    split_ifs <;> first | exact zero_le_one | exact sub_nonneg.mpr (h1 q).le
  · apply Finset.prod_nonneg; intro p _; exact div_nonneg zero_le_one (sub_nonneg.mpr (w_bounds p).2.2.2.le)

end LonelyRunner
