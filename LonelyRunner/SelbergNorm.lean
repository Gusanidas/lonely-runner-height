module

public import LonelyRunner.SelbergWeights
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

@[expose] public section

namespace LonelyRunner

open Finset
open scoped ArithmeticFunction.Moebius

/-- The positive squarefree support and the denominator of the optimal sieve. -/
def sieveSupport (z : ℕ) := (Finset.Ioc 0 z).filter Squarefree

noncomputable def sieveDenom (z : ℕ) : ℝ := ∑ s ∈ sieveSupport z, (1:ℝ)/s.totient

theorem sieveDenom_pos {z : ℕ} (hz : 0 < z) : 0 < sieveDenom z := by
  apply Finset.sum_pos'
  · intro s _; positivity
  · refine ⟨1,Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨Nat.zero_lt_one,hz⟩,squarefree_one⟩,?_⟩
    simp

noncomputable def sieveTerm (z d s : ℕ) : ℝ :=
  if d*s ≤ z ∧ d.Coprime s then (μ d : ℝ)*((d:ℝ)/d.totient)*(1/(s.totient:ℝ)) else 0

/-- The coprime factor form of Selberg's optimal weights. -/
noncomputable def sieveWeight (z d : ℕ) : ℝ :=
  if Squarefree d then (∑ s ∈ sieveSupport z, sieveTerm z d s)/sieveDenom z else 0

theorem sieveWeight_one {z : ℕ} (hz : 0 < z) : sieveWeight z 1 = 1 := by
  have H (s : ℕ) (hs : s ∈ sieveSupport z) : sieveTerm z 1 s = 1/(s.totient:ℝ) := by
    have hs' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hs).1).2
    simp [sieveTerm,hs']
  rw [sieveWeight,ite_eq_left squarefree_one,Finset.sum_congr rfl H]
  exact div_self (sieveDenom_pos hz).ne'

private theorem sum_sieveTerm_bound (z d : ℕ) :
    |∑ s ∈ sieveSupport z, sieveTerm z d s| ≤
      ∑ s ∈ sieveSupport z, if d*s ≤ z then ((d:ℝ)/d.totient)*(1/(s.totient:ℝ)) else 0 := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun s _ => ?_)
  unfold sieveTerm
  split_ifs with h h' h'
  · rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (d:ℝ)/d.totient),
       abs_of_nonneg (by positivity : 0 ≤ 1/(s.totient:ℝ))]
    have hμ : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
    calc
      _ ≤ 1*((d:ℝ)/d.totient)*(1/(s.totient:ℝ)) := by gcongr
      _ = _ := by ring
  · exact (h' h.1).elim
  · rw [abs_zero]; positivity
  · simp

private theorem sieve_column_bound {z s : ℕ} (hs : s ∈ sieveSupport z) :
    (∑ d ∈ Finset.Ioc 0 z, if d*s ≤ z then ((d:ℝ)/d.totient)*(1/(s.totient:ℝ)) else 0) ≤
      (2*z)*((1:ℝ)/((s:ℝ)*s.totient)) := by
  have hsp := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hs).1).1
  have hset : (Finset.Ioc 0 z).filter (fun d => d*s ≤ z) = Finset.Ioc 0 (z/s) := by
    ext d; simp only [Finset.mem_filter,Finset.mem_Ioc]
    exact ⟨fun h => ⟨h.1.1,(Nat.le_div_iff_mul_le hsp).mpr h.2⟩,
      fun h => ⟨⟨h.1,h.2.trans (Nat.div_le_self _ _)⟩,(Nat.le_div_iff_mul_le hsp).mp h.2⟩⟩
  have hfloor : ((z/s:ℕ):ℝ) ≤ (z:ℝ)/s := by
    apply (le_div_iff₀ (by exact_mod_cast hsp)).mpr
    exact_mod_cast Nat.div_mul_le_self z s
  rw [← Finset.sum_filter,hset,← Finset.sum_mul]
  calc
    _ ≤ (2*(z/s:ℕ))*(1/(s.totient:ℝ)) := by gcongr; exact sum_totient_ratio _
    _ ≤ (2*((z:ℝ)/s))*(1/(s.totient:ℝ)) := by gcongr
    _ = _ := by ring

/-- The sharp weight error, obtained by summing first over the complementary factor. -/
theorem sieveWeight_norm {z : ℕ} (hz : 0 < z) :
    ∑ d ∈ Finset.Ioc 0 z, |sieveWeight z d| < 4*z/sieveDenom z := by
  have hG := sieveDenom_pos hz
  let f (d s : ℕ) := if d*s ≤ z then ((d:ℝ)/d.totient)*(1/(s.totient:ℝ)) else 0
  have hrow (d : ℕ) : |sieveWeight z d| ≤ (∑ s ∈ sieveSupport z, f d s)/sieveDenom z := by
    unfold sieveWeight
    split_ifs
    · rw [abs_div,abs_of_pos hG]
      exact div_le_div_of_nonneg_right (sum_sieveTerm_bound _ _) hG.le
    · rw [abs_zero]; apply div_nonneg _ hG.le
      apply Finset.sum_nonneg; intro s _; dsimp [f]; split_ifs <;> positivity
  have H := Finset.sum_le_sum (s := Finset.Ioc 0 z) (fun d _ => hrow d)
  rw [← Finset.sum_div,Finset.sum_comm] at H
  apply H.trans_lt
  apply (div_lt_div_iff_of_pos_right hG).mpr
  calc
    _ ≤ ∑ s ∈ sieveSupport z, (2*z)*((1:ℝ)/((s:ℝ)*s.totient)) := Finset.sum_le_sum (fun _ hs => sieve_column_bound hs)
    _ = (2*z)*∑ s ∈ sieveSupport z, (1:ℝ)/((s:ℝ)*s.totient) := (Finset.mul_sum ..).symm
    _ < (2*z)*2 := mul_lt_mul_of_pos_left (squarefree_euler_sum_lt_two _ fun _ h => (Finset.mem_filter.mp h).2) (by positivity)
    _ = _ := by ring

end LonelyRunner
