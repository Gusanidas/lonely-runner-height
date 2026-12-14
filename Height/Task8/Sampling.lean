module

public import Height.Round2
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
namespace Height.Work8

open Finset MeasureTheory Set

/-- Right-endpoint sums of a decreasing function are bounded by the integral.
    Starting the samples at the first positive point omits the central sample. -/
lemma right_samples_le_integral {f : ℝ → ℝ} (hf : Continuous f)
    (hmono : AntitoneOn f (Ici 0)) {h : ℝ} (hh : 0 ≤ h) (n : ℕ) :
    h * (∑ k ∈ range n, f ((k + 1 : ℕ) * h)) ≤ ∫ t in 0..(n : ℝ) * h, f t := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hb : (n : ℝ) * h ≤ ((n + 1 : ℕ) : ℝ) * h := by gcongr; omega
    have hpiece : h * f (((n + 1 : ℕ) : ℝ) * h) ≤
        ∫ t in (n : ℝ) * h..((n + 1 : ℕ) : ℝ) * h, f t := by
      calc
        _ = ∫ _t in (n : ℝ) * h..((n + 1 : ℕ) : ℝ) * h,
            f (((n + 1 : ℕ) : ℝ) * h) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          push_cast
          ring
        _ ≤ _ := by
          refine intervalIntegral.integral_mono_on hb
            (continuous_const.intervalIntegrable _ _) (hf.intervalIntegrable _ _) ?_
          intro t ht
          exact hmono (show 0 ≤ t from (by positivity : 0 ≤ (n : ℝ) * h).trans ht.1)
            (show 0 ≤ ((n + 1 : ℕ) : ℝ) * h by positivity) ht.2
    rw [sum_range_succ, mul_add]
    exact (add_le_add ih hpiece).trans_eq
      (intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _))

/-- Overlap length of two centered closed intervals after displacing one center. -/
noncomputable def overlap (a b t : ℝ) : ℝ :=
  max 0 (min (2 * min a b) (a + b - |t|))

lemma real_intersection_overlap {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    volume.real (Icc (-a) a ∩ Icc (t - b) (t + b)) = overlap a b t := by
  rw [Icc_inter_Icc, measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal']
  unfold overlap
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    simp only [min_def, max_def]
    split_ifs <;> linarith
  · rw [abs_of_nonpos ht]
    simp only [min_def, max_def]
    split_ifs <;> linarith

lemma overlap_even (a b t : ℝ) : overlap a b (-t) = overlap a b t := by
  simp [overlap]

lemma overlap_continuous (a b : ℝ) : Continuous (overlap a b) := by
  unfold overlap
  fun_prop

lemma overlap_antitone (a b : ℝ) : AntitoneOn (overlap a b) (Ici 0) := by
  intro x hx y hy hxy
  simp only [overlap, abs_of_nonneg hx, abs_of_nonneg hy]
  gcongr

private lemma integral_tent {b s : ℝ} (hb : 0 ≤ b) (hs : b ≤ s) :
    (∫ t in 0..s, max 0 (b - t)) = b^2 / 2 := by
  let f (t : ℝ) := max 0 (b - t)
  have hc : Continuous f := by unfold f; fun_prop
  have hx : (∫ t in b..s, f t) = 0 := by
    rw [← intervalIntegral.integral_zero]
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hs] at ht
    exact max_eq_left (sub_nonpos.mpr ht.1)
  rw [show (∫ t in 0..s, f t) =
    (∫ t in 0..b, f t) + (∫ t in b..s, f t) from
      (intervalIntegral.integral_add_adjacent_intervals
        (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)).symm, hx, add_zero]
  rw [show (∫ t in 0..b, f t) = ∫ t in 0..b, b - t from by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hb] at ht
    exact max_eq_right (sub_nonneg.mpr ht.2)]
  have hconst : Continuous (fun _ : ℝ => b) := continuous_const
  have hid : Continuous (fun t : ℝ => t) := continuous_id
  rw [intervalIntegral.integral_sub (hconst.intervalIntegrable _ _)
    (hid.intervalIntegrable _ _), intervalIntegral.integral_const, integral_id, smul_eq_mul]
  ring

lemma overlap_half_area {a b s : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + b ≤ s) :
    (∫ t in 0..s, overlap a b t) = 2 * a * b := by
  have h0 : 0 ≤ s := by linarith
  have hdiff : |a-b| ≤ s := (abs_le.mpr ⟨by linarith, by linarith⟩)
  have ht (t : ℝ) (ht : t ∈ uIcc 0 s) :
      overlap a b t = max 0 (a+b-t) - max 0 (|a-b|-t) := by
    rw [uIcc_of_le h0] at ht
    unfold overlap
    rw [abs_of_nonneg ht.1]
    rcases le_total a b with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      simp only [max_def, min_def]
      split_ifs <;> linarith
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      simp only [max_def, min_def]
      split_ifs <;> linarith
  rw [intervalIntegral.integral_congr ht, intervalIntegral.integral_sub
    ((by fun_prop : Continuous (fun t : ℝ => max 0 (a+b-t))).intervalIntegrable _ _)
    ((by fun_prop : Continuous (fun t : ℝ => max 0 (|a-b|-t))).intervalIntegrable _ _),
    integral_tent (by linarith) hs, integral_tent (abs_nonneg _) hdiff, sq_abs]
  ring

/-- Bounding the incompatible samples can discard the residue-class
    restriction once the central sample has been removed. -/
lemma overlap_positive_samples {a b h : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hh : 0 ≤ h)
    (n : ℕ) :
    h * (∑ k ∈ range n, overlap a b ((k + 1 : ℕ) * h)) ≤ 2 * a * b := by
  have hle : (n : ℝ) * h ≤ max ((n : ℝ) * h) (a + b) := le_max_left _ _
  have hn : ∀ t, 0 ≤ overlap a b t := fun _ => le_max_left _ _
  refine (right_samples_le_integral (overlap_continuous a b) (overlap_antitone a b) hh n).trans ?_
  calc
    _ ≤ ∫ t in 0..max ((n : ℝ) * h) (a+b), overlap a b t :=
      intervalIntegral.integral_mono_interval le_rfl (by positivity) hle
        (Filter.Eventually.of_forall hn) ((overlap_continuous a b).intervalIntegrable _ _)
    _ = _ := overlap_half_area ha hb (le_max_right _ _)

/-- The analytic part of the parallel charge, after expressing the center
    differences on the refined grid and excluding the compatible samples. -/
lemma overlap_incompatible_samples {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {l r : ℕ} (hl : 0 < l) (hr : 0 < r) (n : ℕ) :
    (2 : ℝ) * (∑ k ∈ (range n).filter (fun k => ¬ r ∣ k+1),
      overlap a b (((k+1 : ℕ) : ℝ) / ((l : ℝ) * r))) ≤ 4 * a * b * l * r := by
  let h : ℝ := 1 / ((l : ℝ) * r)
  have hp : 0 < (l : ℝ) * r := by exact_mod_cast Nat.mul_pos hl hr
  have hh : 0 ≤ h := (one_div_pos.mpr hp).le
  have hs := overlap_positive_samples ha hb hh n
  have ht : ∀ k : ℕ, ((k+1 : ℕ) : ℝ) / ((l : ℝ) * r) = ((k+1 : ℕ) : ℝ) * h :=
    fun k => by rw [div_eq_mul_one_div]
  simp only [ht]
  have hf := sum_le_sum_of_subset_of_nonneg (filter_subset (fun k => ¬ r ∣ k+1) (range n))
    (fun k _ _ => le_max_left (0 : ℝ) (min (2 * min a b) (a+b-|((k+1 : ℕ) : ℝ) * h|)))
  have hh' : h * (∑ k ∈ (range n).filter (fun k => ¬ r ∣ k+1),
      overlap a b (((k+1 : ℕ) : ℝ) * h)) ≤ 2 * a * b :=
    (mul_le_mul_of_nonneg_left hf hh).trans hs
  dsimp [h] at hh'
  rw [one_div, inv_mul_eq_div, div_le_iff₀ hp] at hh'
  dsimp [h]
  rw [one_div]
  linarith only [hh']

end Height.Work8
