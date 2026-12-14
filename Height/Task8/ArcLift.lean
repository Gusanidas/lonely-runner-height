module

public import Height.Task8.Mean
public import Height.Task8.Sampling

@[expose] public section
namespace Height.Work8

open Finset MeasureTheory Set
open scoped Classical
noncomputable section

lemma block_lift_iff {N : ℕ} (hN : 4 ≤ N) (s : ℝ) :
    (s : UnitAddCircle) ∈ Model.block N ↔ ∃ j : ℤ, |s - (j : ℝ)| ≤ 1 / (N : ℝ) := by
  change ‖(s : UnitAddCircle)‖ ≤ 1 / (N : ℝ) ↔ _
  constructor
  · intro h
    exact ⟨round s, by simpa only [UnitAddCircle.norm_eq] using h⟩
  · rintro ⟨j, hj⟩
    have hz : ((j : ℝ) : UnitAddCircle) = 0 :=
      (AddCircle.coe_eq_zero_iff 1).mpr ⟨j, by simp⟩
    have he : ((s - (j : ℝ) : ℝ) : UnitAddCircle) = (s : UnitAddCircle) := by
      rw [AddCircle.coe_sub, hz, sub_zero]
    have hn : (4 : ℝ) ≤ N := by exact_mod_cast hN
    have hs : (1 : ℝ) / N ≤ |(1 : ℝ)| / 2 := by
      have hp : (0 : ℝ) < N := by linarith
      rw [abs_one, div_le_iff₀ hp]
      linarith
    rwa [← he, (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr (hj.trans hs)]

def liftedArc (δ c u : ℝ) (j : ℤ) : Set ℝ :=
  Icc (((j : ℝ) - u) / c - δ / c) (((j : ℝ) - u) / c + δ / c)

lemma block_preimage_eq_iUnion {N : ℕ} (hN : 4 ≤ N) {c : ℝ} (hc : 0 < c) (u : ℝ) :
    (fun t : ℝ => ((c*t + u : ℝ) : UnitAddCircle)) ⁻¹' Model.block N =
      ⋃ j : ℤ, liftedArc (1 / (N : ℝ)) c u j := by
  ext t
  simp only [Set.mem_preimage, block_lift_iff hN, mem_iUnion, liftedArc, Set.mem_Icc, abs_le,
    ← sub_div, ← add_div, le_div_iff₀ hc, div_le_iff₀ hc]
  exact exists_congr fun j => by constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

lemma liftedArc_disjoint {δ c u : ℝ} (hδ : 2 * δ < 1) (hc : 0 < c) :
    Pairwise (fun i j => Disjoint (liftedArc δ c u i) (liftedArc δ c u j)) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro t hi hj
  simp only [liftedArc, Set.mem_Icc, ← sub_div, ← add_div,
    div_le_iff₀ hc, le_div_iff₀ hc] at hi hj
  have hh : (i : ℝ) - (j : ℝ) < 1 ∧ (j : ℝ) - (i : ℝ) < 1 := by
    constructor <;> linarith [hi.1, hi.2, hj.1, hj.2]
  have h1 : i-j < 1 := by exact_mod_cast hh.1
  have h2 : j-i < 1 := by exact_mod_cast hh.2
  exact hij (by omega)

lemma liftedArc_intersection {δ c d u v : ℝ} (hδ : 0 ≤ δ) (hc : 0 < c) (hd : 0 < d)
    (i j : ℤ) :
    volume.real (liftedArc δ c u i ∩ liftedArc δ d v j) =
      overlap (δ/c) (δ/d) (((j : ℝ) - v) / d - ((i : ℝ) - u) / c) := by
  let a := ((i : ℝ) - u) / c
  let b := ((j : ℝ) - v) / d
  let s := Icc (-(δ / c)) (δ / c) ∩ Icc (b-a-δ/d) (b-a+δ/d)
  have he : liftedArc δ c u i ∩ liftedArc δ d v j =
      (fun t : ℝ => t + (-a)) ⁻¹' s := by
    ext t
    simp only [liftedArc, s, mem_inter_iff, Set.mem_Icc, Set.mem_preimage]
    change (a - δ/c ≤ t ∧ t ≤ a + δ/c) ∧ (b - δ/d ≤ t ∧ t ≤ b + δ/d) ↔ _
    constructor <;> rintro ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩⟩ <;>
      exact ⟨⟨by linarith, by linarith⟩,⟨by linarith, by linarith⟩⟩
  rw [he, (measurePreserving_add_right (volume : Measure ℝ) (-a)).measureReal_preimage
    (measurableSet_Icc.inter measurableSet_Icc).nullMeasurableSet]
  exact real_intersection_overlap (div_nonneg hδ hc.le) (div_nonneg hδ hd.le)

/-- A lifted arc of radius below one half lies in a single fundamental
    interval. Intersecting it with a measurable circle set preserves volume
    under this lift. -/
lemma centered_arc_inter_measure {a : ℝ} (ha' : a < 1/2)
    {B : Set UnitAddCircle} (hB : MeasurableSet B) :
    volume.real (((↑) : ℝ → UnitAddCircle) '' Icc (-a) a ∩ B) =
      volume.real (Icc (-a) a ∩ ((↑) : ℝ → UnitAddCircle) ⁻¹' B) := by
  let mk : ℝ → UnitAddCircle := (↑)
  let A := Icc (-a) a
  have hcompact : IsCompact (mk '' A) := isCompact_Icc.image (AddCircle.continuous_mk' 1)
  have hA : A ⊆ Ioc (-(1/2 : ℝ)) (-(1/2 : ℝ) + 1) := fun _ ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have he : mk ⁻¹' (mk '' A ∩ B) ∩ Ioc (-(1/2 : ℝ)) (-(1/2 : ℝ) + 1) = A ∩ mk ⁻¹' B := by
    ext t
    constructor
    · rintro ⟨⟨⟨s, hs, hst⟩, htB⟩, ht⟩
      exact ⟨(AddCircle.coe_eq_coe_iff_of_mem_Ioc (hA hs) ht).mp hst ▸ hs, htB⟩
    · rintro ⟨htA, htB⟩
      exact ⟨⟨⟨t, htA, rfl⟩, htB⟩, hA htA⟩
  change volume.real (mk '' A ∩ B) = volume.real (A ∩ mk ⁻¹' B)
  simp only [measureReal_def]
  rw [AddCircle.add_projection_respects_measure 1 (-(1/2 : ℝ)) (hcompact.isClosed.measurableSet.inter hB)]
  exact congrArg (fun A : Set ℝ => (volume A).toReal) he

/-- Intersecting one lifted arc with a periodic family reduces to a finite sum
    of the real overlap lengths. The index set can be any range containing
    every intersecting member of the periodic family. -/
lemma centered_arc_inter_lifted {N : ℕ} (hN : 4 ≤ N) {a c : ℝ} (ha : 0 ≤ a) (ha' : a < 1/2)
    (hc : 0 < c) (u : ℝ) (J : Finset ℤ)
    (hJ : ∀ j : ℤ, (Icc (-a) a ∩ liftedArc (1 / (N : ℝ)) c u j).Nonempty → j ∈ J)
    {B : Set UnitAddCircle} (hB : MeasurableSet B)
    (hpre : ((↑) : ℝ → UnitAddCircle) ⁻¹' B =
      (fun t : ℝ => ((c*t + u : ℝ) : UnitAddCircle)) ⁻¹' Model.block N) :
    volume.real (((↑) : ℝ → UnitAddCircle) '' Icc (-a) a ∩ B) =
      ∑ j ∈ J, overlap a (1 / (N : ℝ) / c) (((j : ℝ) - u) / c) := by
  let S (j : ℤ) := Icc (-a) a ∩ liftedArc (1 / (N : ℝ)) c u j
  rw [centered_arc_inter_measure ha' hB, hpre, block_preimage_eq_iUnion hN hc u]
  have he : Icc (-a) a ∩ ⋃ j : ℤ, liftedArc (1 / (N : ℝ)) c u j = ⋃ j ∈ J, S j := by
    ext t
    simp only [mem_inter_iff, mem_iUnion, S]
    exact ⟨fun ⟨ht, j, hj⟩ => ⟨j, hJ j ⟨t, ht, hj⟩, ht, hj⟩,
      fun ⟨j, _, ht, hj⟩ => ⟨ht, j, hj⟩⟩
  rw [he]
  have hn : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hδ : (2 : ℝ) * (1 / N) < 1 := by
    rw [mul_one_div, div_lt_iff₀ (by linarith : (0 : ℝ) < N)]
    linarith
  have hm (j : ℤ) : MeasurableSet (S j) := measurableSet_Icc.inter measurableSet_Icc
  have hd (i j : ℤ) (hij : i ≠ j) : Disjoint (S i) (S j) :=
    Disjoint.mono inter_subset_right inter_subset_right (liftedArc_disjoint hδ hc hij)
  have hf (j : ℤ) : volume (S j) ≠ ⊤ :=
    ((measure_mono (inter_subset_left : S j ⊆ Icc (-a) a)).trans_lt
      (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)).ne
  rw [measureReal_def, measure_biUnion_finset (fun i _ j _ hij => hd i j hij) (fun j _ => hm j),
    ENNReal.toReal_sum (fun j _ => hf j)]
  refine sum_congr rfl fun j _ => ?_
  let b := ((j : ℝ) - u) / c
  have hs : S j = Icc (-a) a ∩ Icc (b - 1 / (N : ℝ) / c) (b + 1 / (N : ℝ) / c) := rfl
  exact hs ▸ real_intersection_overlap ha (by positivity)

def centeredArc (δ : ℝ) : Set UnitAddCircle :=
  ((↑) : ℝ → UnitAddCircle) '' Icc (-δ) δ

def translatedArc (δ : ℝ) (j : UnitAddCircle) : Set UnitAddCircle :=
  (fun t : UnitAddCircle => t - j) ⁻¹' centeredArc δ

lemma centeredArc_measurable (δ : ℝ) : MeasurableSet (centeredArc δ) :=
  (isCompact_Icc.image (AddCircle.continuous_mk' 1)).isClosed.measurableSet

lemma translatedArc_measurable (δ : ℝ) (j : UnitAddCircle) : MeasurableSet (translatedArc δ j) :=
  (centeredArc_measurable δ).preimage (measurable_id.sub_const j)

lemma circle_nsmul_block {N c : ℕ} [NeZero c] (hN : 4 ≤ N) :
    (fun t : UnitAddCircle => c • t) ⁻¹' Model.block N =
      ⋃ j : ZMod c, translatedArc (1 / (N : ℝ) / c) (ZMod.toAddCircle j) := by
  obtain hc : (0 : ℝ) < c := Nat.cast_pos.mpr (NeZero.pos c)
  ext t
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective t
  change c • (s : UnitAddCircle) ∈ Model.block N ↔ _
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul, block_lift_iff hN]
  simp only [mem_iUnion, translatedArc, Set.mem_preimage, centeredArc, Set.mem_image]
  constructor
  · rintro ⟨j,hj⟩
    let v := s - (j : ℝ) / c
    have hv : v = ((c : ℝ) * s - (j : ℝ)) / c := by
      dsimp [v]
      field_simp
    refine ⟨(j : ZMod c), v, ?_, ?_⟩
    · rw [hv, Set.mem_Icc, ← abs_le, abs_div, abs_of_pos hc, div_le_div_iff_of_pos_right hc]
      exact hj
    · rw [ZMod.toAddCircle_intCast]
      exact AddCircle.coe_sub (p := (1 : ℝ)) s ((j : ℝ) / c)
  · rintro ⟨j, v, hv, h⟩
    change (v : UnitAddCircle) = (s : UnitAddCircle) - ZMod.toAddCircle j at h
    have he : (s - v - (j.val : ℝ) / c : ℝ) = ((round (s - v - j.val / c) : ℤ) : ℝ) := by
      have hz : ((s - v - (j.val : ℝ) / c : ℝ) : UnitAddCircle) = 0 := by
        rw [AddCircle.coe_sub, AddCircle.coe_sub, ← ZMod.toAddCircle_apply, h]
        abel
      have hh := congrArg norm hz
      rw [norm_zero, UnitAddCircle.norm_eq, abs_eq_zero, sub_eq_zero] at hh
      exact hh
    let k : ℤ := (c : ℤ) * round (s - v - j.val / c) + (j.val : ℤ)
    have h1 : (c : ℝ)*s - (k : ℝ) = (c : ℝ)*v := by
      dsimp [k]
      push_cast
      have hmul := congrArg (fun x : ℝ => (c : ℝ) * x) he
      have hcancel : (c : ℝ) * (j.val / (c : ℝ)) = j.val := by field_simp
      rw [mul_sub, mul_sub, hcancel] at hmul
      linarith
    refine ⟨k, ?_⟩
    rw [h1, abs_mul, abs_of_pos hc, ← le_div_iff₀' hc]
    exact abs_le.mpr hv

lemma circle_nsmul_arcs_disjoint {N c : ℕ} [NeZero c] (hN : 4 ≤ N) :
    Pairwise (fun i j : ZMod c => Disjoint
      (translatedArc (1 / (N : ℝ) / c) (ZMod.toAddCircle i))
      (translatedArc (1 / (N : ℝ) / c) (ZMod.toAddCircle j))) := by
  intro i j hij
  rw [Set.disjoint_left]
  intro t hi hj
  obtain ⟨x, hx, hx'⟩ := hi
  obtain ⟨y, hy, hy'⟩ := hj
  have hc : (0 : ℝ) < c := Nat.cast_pos.mpr (NeZero.pos c)
  have hN' : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have ht : (1 : ℝ) / N < 1/2 := by
    rw [div_lt_iff₀ (by linarith : (0 : ℝ) < N)]
    linarith
  have hzero (k : ZMod c) : c • ZMod.toAddCircle k = 0 := by
    rw [← map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]
  have hx'' : c • (x : UnitAddCircle) = c • t := by
    rw [hx', smul_sub, hzero, sub_zero]
  have hy'' : c • (y : UnitAddCircle) = c • t := by
    rw [hy', smul_sub, hzero, sub_zero]
  have hs (x : ℝ) (hx : x ∈ Icc (-(1/(N : ℝ)/c)) (1/(N : ℝ)/c)) :
      c*x ∈ Ioc (-(1/2 : ℝ)) (-(1/2 : ℝ) + 1) := by
    rw [Set.mem_Icc, ← neg_div, div_le_iff₀ hc, le_div_iff₀ hc] at hx
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have he := hx''.trans hy''.symm
  rw [← AddCircle.coe_nsmul, ← AddCircle.coe_nsmul, nsmul_eq_mul, nsmul_eq_mul] at he
  have hxy := (AddCircle.coe_eq_coe_iff_of_mem_Ioc (hs _ hx) (hs _ hy)).mp he
  have hEq : x = y := mul_left_cancel₀ hc.ne' hxy
  rw [hEq, hy'] at hx'
  apply hij (ZMod.toAddCircle_injective c ?_)
  change t - ZMod.toAddCircle j = t - ZMod.toAddCircle i at hx'
  simpa only [sub_sub_cancel] using (congrArg (fun y : UnitAddCircle => t-y) hx').symm

end
end Height.Work8
