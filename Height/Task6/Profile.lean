module

public import Height.Task6.Retained
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! The real-line interval overlap profile and its symmetric shift averages. -/
@[expose] public section
noncomputable section
namespace Height.Work6

open MeasureTheory
open scoped ENNReal

def intervalProfile (a b x : ℝ) : ℝ :=
  max 0 (min (2*a) (min (2*b) (a+b-|x|)))

theorem intervalProfile_nonneg (a b x : ℝ) : 0 ≤ intervalProfile a b x :=
  le_max_left _ _

theorem intervalProfile_even (a b : ℝ) : Function.Even (intervalProfile a b) := by
  intro x
  simp [intervalProfile]

theorem intervalProfile_continuous (a b : ℝ) : Continuous (intervalProfile a b) := by
  unfold intervalProfile
  fun_prop

theorem intervalProfile_antitone (a b : ℝ) : AntitoneOn (intervalProfile a b) (Set.Ici 0) := by
  intro x hx y _ hxy
  rw [intervalProfile, intervalProfile, abs_of_nonneg hx, abs_of_nonneg (hx.trans hxy)]
  gcongr

theorem intervalProfile_mass (a b x : ℝ) :
    volume (Set.Icc (-a) a ∩ Set.Icc (x-b) (x+b)) =
      ENNReal.ofReal (intervalProfile a b x) := by
  rw [Set.Icc_inter_Icc, Real.volume_Icc]
  have he : min a (x+b) - max (-a) (x-b) =
      min (2*a) (min (2*b) (a+b-|x|)) := by
    rcases le_total 0 x with hx | hx
    · simp only [abs_of_nonneg hx, min_def, max_def]
      split_ifs <;> linarith
    · simp only [abs_of_nonpos hx, min_def, max_def]
      split_ifs <;> linarith
  rw [he, intervalProfile, ENNReal.ofReal_max, ENNReal.ofReal_zero, zero_max]

def intervalAverage (f : ℝ → ℝ) (h x : ℝ) : ℝ :=
  if h = 0 then f x else (∫ y in x-h..x+h, f y) / (2*h)

theorem intervalAverage_even {f : ℝ → ℝ} (hf : Function.Even f) (h : ℝ) :
    Function.Even (intervalAverage f h) := by
  intro x
  by_cases hz : h = 0
  · simpa [intervalAverage, hz] using hf x
  · have he := intervalIntegral.integral_comp_neg (a := x-h) (b := x+h) f
    rw [show (fun y : ℝ => f (-y)) = f from funext hf, neg_add, neg_sub] at he
    simp only [intervalAverage, ite_eq_right hz]
    rw [show -x - h = -x + -h by ring, show -x+h = h-x by ring, ← he]

theorem intervalAverage_antitone {f : ℝ → ℝ} (hf : Continuous f) (he : Function.Even f)
    (hm : AntitoneOn f (Set.Ici 0)) {h : ℝ} (hh : 0 ≤ h) :
    AntitoneOn (intervalAverage f h) (Set.Ici 0) := by
  rcases hh.eq_or_lt with rfl | hh
  · intro x hx y hy hxy
    simpa [intervalAverage] using hm hx hy hxy
  let F (x : ℝ) := ∫ y in (0:ℝ)..x, f y
  have hF (x : ℝ) : HasDerivAt F (f x) x :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable ..)
      hf.aestronglyMeasurable.stronglyMeasurableAtFilter (hf.continuousAt)
  have hsplit (x : ℝ) : intervalAverage f h x = (F (x+h) - F (x-h)) / (2*h) := by
    rw [intervalAverage, ite_eq_right hh.ne']
    dsimp [F]
    rw [intervalIntegral.integral_interval_sub_left (hf.intervalIntegrable ..)
      (hf.intervalIntegrable ..)]
  have hderiv (x : ℝ) : HasDerivAt (intervalAverage f h)
      ((f (x+h) - f (x-h)) / (2*h)) x := by
    rw [show intervalAverage f h = _ from funext hsplit]
    simpa only [Function.comp_apply, id_eq, Pi.sub_apply, mul_one] using
      (((hF (x+h)).comp x ((hasDerivAt_id x).add_const h)).sub
        ((hF (x-h)).comp x ((hasDerivAt_id x).sub_const h))).div_const (2*h)
  apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun x _ => (hderiv x).continuousAt.continuousWithinAt)
    (fun x _ => (hderiv x).differentiableAt.differentiableWithinAt)
  intro x hx
  have hx0 : 0 ≤ x := (interior_subset hx : x ∈ Set.Ici (0:ℝ))
  have habs : |x-h| ≤ x+h := abs_le.mpr ⟨by linarith, by linarith⟩
  have heq : f |x-h| = f (x-h) := by
    rcases le_total 0 (x-h) with hh' | hh'
    · rw [abs_of_nonneg hh']
    · rw [abs_of_nonpos hh', he]
  have hle := hm (abs_nonneg (x-h)) (show 0 ≤ x+h by positivity) habs
  rw [(hderiv x).deriv]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (heq ▸ hle)) (by positivity)

/-- Upper samples on a positive lattice are bounded by the integral of any
nonnegative decreasing profile. The multiplication by the mesh is explicit. -/
theorem positive_grid_le {f : ℝ → ℝ≥0∞} (hf : AntitoneOn f (Set.Ici 0))
    {δ : ℝ} (hδ : 0 < δ) :
    (∑' j : ℕ, f (((j:ℝ)+1)*δ) * ENNReal.ofReal δ) ≤ ∫⁻ x in Set.Ioi 0, f x := by
  let cell (j : ℕ) := Set.Ioc ((j:ℝ)*δ) (((j:ℝ)+1)*δ)
  have hm (j : ℕ) : MeasurableSet (cell j) := measurableSet_Ioc
  have hpair : Pairwise (fun i j => Disjoint (cell i) (cell j)) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (by omega)).symm
    apply Set.disjoint_left.mpr
    rintro t ⟨_, ht⟩ ⟨ht', _⟩
    have hcast : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
    exact (ht.trans (mul_le_mul_of_nonneg_right hcast hδ.le)).not_gt ht'
  have hsub : (⋃ j, cell j) ⊆ Set.Ioi 0 :=
    Set.iUnion_subset fun _ _ hx => (mul_nonneg (Nat.cast_nonneg _) hδ.le).trans_lt hx.1
  calc
    _ ≤ ∑' j : ℕ, ∫⁻ x in cell j, f x := by
      apply tsum_le_tsum
      intro j
      have hc : volume (cell j) = ENNReal.ofReal δ := by
        rw [Real.volume_Ioc]
        congr 1
        ring
      change f (((j:ℝ)+1)*δ) * ENNReal.ofReal δ ≤ ∫⁻ x in cell j, f x
      rw [← hc, ← setLIntegral_const]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem (hm j)] with t ht
      have h0 : (0:ℝ) ≤ (j:ℝ)*δ := mul_nonneg (Nat.cast_nonneg _) hδ.le
      exact hf (h0.trans ht.1.le) (h0.trans (le_of_lt (by nlinarith [hδ]))) ht.2
    _ = ∫⁻ x in ⋃ j, cell j, f x := (lintegral_iUnion hm hpair _).symm
    _ ≤ _ := lintegral_mono_set hsub

end Height.Work6
