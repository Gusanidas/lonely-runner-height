module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

namespace LonelyRunner

open Real Set MeasureTheory

/-- An anchored-rectangle counting bound integrated along a hyperbola, in logarithmic coordinates. -/
theorem logarithmic_packing {ι : Type*} (T : Finset ι) (f g : ι → ℝ) {b X Y C : ℝ} (hb : 0 ≤ b)
    (hX : 0 < X) (hY : 0 < Y) (hC : 0 < C) (hCxy : C ≤ X*Y)
    (hf : ∀ i ∈ T,0 < f i ∧ f i ≤ X) (hg : ∀ i ∈ T,0 < g i ∧ g i ≤ Y)
    (hbox : ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
      ((T.filter (fun i => f i ≤ A ∧ g i ≤ B)).card:ℝ) ≤ b*A*B) :
    (∑ i ∈ T, max (log C-log (g i)-log (f i)) 0) ≤ b*C*(2+log (X*Y/C)) := by
  classical
  let a := log C-log Y
  let d := log X
  have had : a ≤ d := by
    have H := Real.log_le_log hC hCxy
    rw [Real.log_mul hX.ne' hY.ne'] at H; dsimp [a,d]; linarith
  let F (i : ι) (s : ℝ) := (Icc (log (f i)) (log C-log (g i))).indicator (fun _ => (1:ℝ)) s
  have hint (i : ι) : Integrable (F i) := (integrableOn_const (measure_Icc_lt_top (μ := volume)).ne).integrable_indicator measurableSet_Icc
  have hmass (i : ι) : ∫ s, F i s = max (log C-log (g i)-log (f i)) 0 := by
    rw [show (F i) = _ from rfl,integral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul,mul_one,volume_real_Icc]
  let L (s : ℝ) := (Iic a).indicator (fun z => b*Y*exp z) s
  let M (s : ℝ) := (Ioc a d).indicator (fun _ => b*C) s
  let R (s : ℝ) := (Ioi d).indicator (fun z => b*X*C*exp (-z)) s
  have hL : Integrable L := (integrable_indicator_iff measurableSet_Iic).mpr ((integrableOn_exp_Iic a).const_mul (b*Y))
  have hM : Integrable M := (integrableOn_const (measure_Ioc_lt_top (μ := volume)).ne).integrable_indicator measurableSet_Ioc
  have hR : Integrable R := (integrable_indicator_iff measurableSet_Ioi).mpr ((integrableOn_exp_neg_Ioi d).const_mul (b*X*C))
  have hbnd (s : ℝ) : ∑ i ∈ T, F i s ≤ L s+M s+R s := by
    let A := min X (exp s)
    let B := min Y (C*exp (-s))
    have hset (i : ι) (hi : i ∈ T) : s ∈ Icc (log (f i)) (log C-log (g i)) ↔ f i ≤ A ∧ g i ≤ B := by
      have hf' := hf i hi; have hg' := hg i hi
      have hc : log (g i) ≤ log C-s ↔ g i ≤ C*exp (-s) := by
        rw [← Real.exp_le_exp,Real.exp_log hg'.1,sub_eq_add_neg,Real.exp_add,Real.exp_log hC]
      rw [Set.mem_Icc,Real.log_le_iff_le_exp hf'.1,show s ≤ log C-log (g i) ↔ log (g i) ≤ log C-s by constructor <;> intro H <;> linarith,hc]
      simp only [A,B,le_min_iff,hf'.2,hg'.2,true_and]
    have hcnt : (∑ i ∈ T,F i s) = ((T.filter (fun i => f i ≤ A ∧ g i ≤ B)).card:ℝ) := by
      rw [Finset.card_eq_sum_ones,Nat.cast_sum,Finset.sum_filter]; apply Finset.sum_congr rfl
      intro i hi; simp only [F,Set.indicator,hset i hi,Nat.cast_one]
    have hrow := hbox A B (le_min hX.le (exp_pos s).le) (le_min hY.le (mul_nonneg hC.le (exp_pos _).le))
    rw [hcnt]; apply hrow.trans
    have hB : 0 ≤ B := le_min hY.le (mul_nonneg hC.le (exp_pos _).le)
    by_cases h : s ≤ a
    · have hnot : ¬ a < s := h.not_gt
      have hnd := (h.trans had).not_gt
      simp only [L,M,R,Set.indicator_of_mem (Set.mem_Iic.mpr h),Set.indicator_of_notMem
        (show s ∉ Ioc a d from fun H => hnot H.1),Set.indicator_of_notMem (show s ∉ Ioi d from hnd),add_zero]
      exact (mul_le_mul (mul_le_mul_of_nonneg_left (min_le_right X _) hb) (min_le_left Y _) hB (mul_nonneg hb (exp_pos _).le)).trans_eq (by ring)
    · by_cases j : s ≤ d
      · simp only [L,M,R,Set.indicator_of_notMem (show s ∉ Iic a from h),Set.indicator_of_mem (Set.mem_Ioc.mpr ⟨lt_of_not_ge h,j⟩),
          Set.indicator_of_notMem (show s ∉ Ioi d from j.not_gt),zero_add,add_zero]
        apply (mul_le_mul (mul_le_mul_of_nonneg_left (min_le_right X _) hb) (min_le_right Y _) hB (mul_nonneg hb (exp_pos _).le)).trans_eq
        rw [Real.exp_neg]; field_simp [Real.exp_ne_zero]
      · simp only [L,M,R,Set.indicator_of_notMem (show s ∉ Iic a from h),Set.indicator_of_notMem (show s ∉ Ioc a d from fun H => j H.2),
          Set.indicator_of_mem (show s ∈ Ioi d from lt_of_not_ge j),zero_add]
        exact (mul_le_mul (mul_le_mul_of_nonneg_left (min_le_left X _) hb) (min_le_right Y _) hB (mul_nonneg hb hX.le)).trans_eq (by ring)
  have HI := integral_mono (integrable_finsetSum T fun i _ => hint i) ((hL.add hM).add hR) hbnd
  rw [integral_finsetSum T (fun i _ => hint i),Finset.sum_congr rfl (fun i _ => hmass i),integral_add' (hL.add hM) hR,integral_add' hL hM] at HI
  have IL : ∫ s, L s = b*C := by
    change (∫ s, (Iic a).indicator (fun z => b*Y*exp z) s)=_
    rw [integral_indicator measurableSet_Iic,integral_const_mul,integral_exp_Iic]
    dsimp [a]; rw [Real.exp_sub,Real.exp_log hC,Real.exp_log hY]; field_simp
  have IM : ∫ s, M s = b*C*(d-a) := by
    change (∫ s, (Ioc a d).indicator (fun _ => b*C) s)=_
    rw [integral_indicator measurableSet_Ioc,setIntegral_const,smul_eq_mul,Real.volume_real_Ioc_of_le had,mul_comm]
  have IR : ∫ s, R s = b*C := by
    change (∫ s, (Ioi d).indicator (fun z => b*X*C*exp (-z)) s)=_
    rw [integral_indicator measurableSet_Ioi,integral_const_mul,integral_exp_neg_Ioi,Real.exp_neg,Real.exp_log hX]; field_simp
  rw [IL,IM,IR] at HI
  apply HI.trans_eq
  dsimp [d,a]; rw [Real.log_div (mul_pos hX hY).ne' hC.ne',Real.log_mul hX.ne' hY.ne']; ring

end LonelyRunner
