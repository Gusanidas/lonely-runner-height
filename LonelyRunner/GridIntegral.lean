module

public import LonelyRunner.DenseLayer

@[expose] public section

open Set MeasureTheory Finset
namespace LonelyRunner

/-- Left rectangles, with each right endpoint assigned to its preceding cell. -/
noncomputable def gridEnvelope (N : ℕ) (w : ℝ) (v : ℕ → ℝ) (t : ℝ) :=
  ∑ i ∈ Finset.range N,(Ioc ((i:ℝ)*w) (((i:ℝ)+1)*w)).indicator (fun _ => v i) t

theorem gridEnvelope_nonneg {v : ℕ → ℝ} (N : ℕ) (w : ℝ) (hv : ∀ i,0 ≤ v i) (t : ℝ) :
    0 ≤ gridEnvelope N w v t := Finset.sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => hv i) _

private theorem grid_term_integrable (w : ℝ) (v : ℕ → ℝ) (i : ℕ) (a b : ℝ) :
    IntervalIntegrable ((Ioc ((i:ℝ)*w) (((i:ℝ)+1)*w)).indicator (fun _ => v i)) volume a b := by
  rw [intervalIntegrable_iff]
  exact (integrableOn_const (measure_Ioc_lt_top (μ := volume)).ne).indicator measurableSet_Ioc

theorem gridEnvelope_integrable (N : ℕ) (w : ℝ) (v : ℕ → ℝ) (a b : ℝ) :
    IntervalIntegrable (gridEnvelope N w v) volume a b := by
  have H := IntervalIntegrable.sum (Finset.range N) (fun i _ => grid_term_integrable w v i a b)
  convert H using 1; funext t; simp [gridEnvelope]

theorem gridEnvelope_integral (N : ℕ) {w : ℝ} (hw : 0 ≤ w) (v : ℕ → ℝ) :
    (∫ t in (0:ℝ)..(N:ℝ)*w,gridEnvelope N w v t) = w*∑ i ∈ Finset.range N,v i := by
  have H (i : ℕ) (hi : i ∈ Finset.range N) :
      (∫ t in (0:ℝ)..(N:ℝ)*w,(Ioc ((i:ℝ)*w) (((i:ℝ)+1)*w)).indicator (fun _ => v i) t)=w*v i := by
    have hI : Ioc ((i:ℝ)*w) (((i:ℝ)+1)*w) ⊆ Ioc (0:ℝ) ((N:ℝ)*w) :=
      Ioc_subset_Ioc (mul_nonneg (Nat.cast_nonneg _) hw) (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.mem_range.mp hi : (i:ℝ)+1 ≤ N) hw)
    rw [intervalIntegral.integral_of_le (mul_nonneg (Nat.cast_nonneg _) hw),setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.mpr hI,setIntegral_const,Measure.real,Real.volume_Ioc]
    rw [ENNReal.toReal_ofReal (by nlinarith only [hw])]
    simp only [smul_eq_mul]; ring
  unfold gridEnvelope
  rw [intervalIntegral.integral_finsetSum (fun i _ => grid_term_integrable w v i 0 _),Finset.mul_sum]
  exact Finset.sum_congr rfl H

theorem gridEnvelope_cell {N : ℕ} {w t : ℝ} (hw : 0 < w) (ht : 0 < t) (hN : t ≤ (N:ℝ)*w)
    (v : ℕ → ℝ) : ∃ i < N,(i:ℝ)*w < t ∧ t ≤ ((i:ℝ)+1)*w ∧ gridEnvelope N w v t=v i := by
  let k := ⌈t/w⌉₊
  have hk : 0 < k := Nat.ceil_pos.mpr (div_pos ht hw)
  have hkN : k ≤ N := Nat.ceil_le.mpr ((div_le_iff₀ hw).mpr hN)
  let i := k-1
  have hi : i < N := by dsimp [i]; omega
  have hik : i+1=k := by dsimp [i]; omega
  have hcut : (i:ℝ)*w < t := by
    apply (lt_div_iff₀ hw).mp
    apply (Nat.lt_ceil).mp
    change i < k; omega
  have hend : t ≤ ((i:ℝ)+1)*w := by
    apply (div_le_iff₀ hw).mp
    have H : t/w ≤ (k:ℝ) := Nat.le_ceil _
    rw [← hik,Nat.cast_add,Nat.cast_one] at H; exact H
  refine ⟨i,hi,hcut,hend,?_⟩
  unfold gridEnvelope
  rw [Finset.sum_eq_single i]
  · exact Set.indicator_of_mem (show t ∈ Ioc ((i:ℝ)*w) (((i:ℝ)+1)*w) from ⟨hcut,hend⟩) _
  · intro j _ hj
    apply Set.indicator_of_notMem
    intro h
    rcases lt_or_gt_of_ne hj with H|H
    · have hji : (j:ℝ)+1 ≤ i := by exact_mod_cast H
      exact hcut.not_ge (h.2.trans (mul_le_mul_of_nonneg_right hji hw.le))
    · have hij : (i:ℝ)+1 ≤ j := by exact_mod_cast H
      exact h.1.not_ge (hend.trans (mul_le_mul_of_nonneg_right hij hw.le))
  · intro h; exact (h (Finset.mem_range.mpr hi)).elim

end LonelyRunner
