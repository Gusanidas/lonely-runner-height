module

public import Height.Round3
public import Height.Task10.Geometry
public import Height.Task7.Rows
public import Mathlib.Topology.Algebra.Group.OpenMapping
import all Height.Task7.Rows

@[expose] public section

/-! A grid density descends through multiplication by its denominator.
Its possible discontinuities on the quotient lie at the images of the two
arc endpoints. -/
namespace Height.Work10

open Filter Finset MeasureTheory Translation Work8
open scoped Classical Topology
noncomputable section

lemma qsmul_surjective {q : ℕ} (hq : 0 < q) :
    Function.Surjective (fun t : Circle => q • t) := by
  simpa [natCast_zsmul] using DivisibleBy.surjective_smul Circle ℤ
    (show (q : ℤ) ≠ 0 by exact_mod_cast hq.ne')

private lemma qsmul_open {q : ℕ} (hq : 0 < q) :
    IsOpenQuotientMap (fun t : Circle => q • t) := by
  let f : Circle →+ Circle := nsmulAddMonoidHom q
  exact ⟨qsmul_surjective hq, continuous_nsmul q,
    f.isOpenMap_of_sigmaCompact (qsmul_surjective hq) (continuous_nsmul q)⟩

private lemma density_eq_of_nsmul_eq {N q : ℕ} (hq : 0 < q) {v t : Circle}
    (h : q • v = q • t) : density N q v = density N q t := by
  obtain ⟨j, hj⟩ := torsion_residue hq (v - t) (by rw [smul_sub, h, sub_self])
  have he : v = t + residue q j := by rw [← hj]; abel
  rw [he, density_add_residue hq]

def quotientDensity (N q : ℕ) (hq : 0 < q) (y : Circle) : ℝ :=
  density N q ((qsmul_surjective hq y).choose)

lemma quotientDensity_nsmul (N : ℕ) {q : ℕ} (hq : 0 < q) (t : Circle) :
    quotientDensity N q hq (q • t) = density N q t :=
  density_eq_of_nsmul_eq hq (qsmul_surjective hq (q • t)).choose_spec

private lemma residue_torsion {q : ℕ} (hq : 0 < q) (j : Fin q) :
    q • residue q j = 0 := by
  let _ : NeZero q := ⟨hq.ne'⟩
  rw [residue, ← ZMod.toAddCircle_natCast (N := q) j.val, ← map_nsmul, nsmul_eq_mul,
    ZMod.natCast_self, zero_mul, map_zero]

def quotientEnds (N q : ℕ) : Finset Circle :=
  (Work7.endpoints N).image fun t => q • t

lemma quotientEnds_card (N q : ℕ) : (quotientEnds N q).card ≤ 2 := by
  apply card_image_le.trans
  unfold Work7.endpoints
  exact (card_insert_le _ _).trans (by simp)

private lemma blockIndicator_local {N : ℕ} {t : Circle} (h : t ∉ frontier (Model.block N)) :
    ∀ᶠ v in 𝓝 t, blockIndicator N v = blockIndicator N t := by
  have ht : t ∈ interior (Model.block N) ∪ interior (Model.block N)ᶜ := by
    rw [← compl_frontier_eq_union_interior]
    exact h
  rcases ht with ht | ht
  · filter_upwards [isOpen_interior.mem_nhds ht] with v hv
    simp [blockIndicator, interior_subset hv, interior_subset ht]
  · filter_upwards [isOpen_interior.mem_nhds ht] with v hv
    have huv : v ∉ Model.block N := interior_subset hv
    have hut : t ∉ Model.block N := interior_subset ht
    simp [blockIndicator, huv, hut]

private lemma density_local {N q : ℕ} (hq : 0 < q) {t : Circle}
    (h : q • t ∉ quotientEnds N q) : ∀ᶠ v in 𝓝 t, density N q v = density N q t := by
  have hl (j : Fin q) : ∀ᶠ v in 𝓝 t,
      blockIndicator N (v + residue q j) = blockIndicator N (t + residue q j) := by
    have he : t + residue q j ∉ frontier (Model.block N) := by
      intro hf
      apply h
      refine mem_image.mpr ⟨_, Work7.frontier_block hf, ?_⟩
      rw [smul_add, residue_torsion hq, add_zero]
    exact ((continuous_id.add_const _).continuousAt (x := t)).eventually (blockIndicator_local he)
  filter_upwards [eventually_all.mpr hl] with v hv
  simp only [density_eq_sum, hv]

lemma quotientDensity_local {N q : ℕ} (hq : 0 < q) {y : Circle}
    (h : y ∉ quotientEnds N q) :
    ∀ᶠ v in 𝓝 y, quotientDensity N q hq v = quotientDensity N q hq y := by
  obtain ⟨t, rfl⟩ := qsmul_surjective hq y
  rw [← (qsmul_open hq).map_nhds_eq t]
  exact eventually_map.mpr (by simpa only [quotientDensity_nsmul] using density_local hq h)

lemma quotientDensity_measurable (N : ℕ) {q : ℕ} (hq : 0 < q) :
    Measurable (quotientDensity N q hq) := by
  suffices h : ContinuousOn (quotientDensity N q hq) (quotientEnds N q : Set Circle)ᶜ by
    apply h.measurable_of_countable_compl
    simpa using (quotientEnds N q).finite_toSet.countable
  intro x hx
  apply ContinuousAt.continuousWithinAt
  apply (continuousAt_const (y := quotientDensity N q hq x)).congr
  filter_upwards [quotientDensity_local hq hx] with y hy
  exact hy.symm

lemma quotientDensity_range (N : ℕ) {q : ℕ} (hq : 0 < q) (x : Circle) :
    0 ≤ quotientDensity N q hq x ∧ quotientDensity N q hq x ≤ 1 := by
  obtain ⟨t, rfl⟩ := qsmul_surjective hq x
  rw [quotientDensity_nsmul, density]
  refine ⟨by positivity, (div_le_one (by exact_mod_cast hq)).mpr ?_⟩
  exact_mod_cast (card_filter_le _ _).trans_eq (by simp)

lemma Z_through_primitive {N M d : ℕ} {r : Row d} {a : Vec d} {c : ℤ}
    (hs : ∀ k, r.a k = c * a k) (hd : r.q ∣ M) (x : Torus d) :
    Z N M r x = quotientDensity N r.q r.pos (c • direction a (M • x)) := by
  have he : r.q • phase M r x = c • direction a (M • x) := by
    rw [phase, smul_smul, Nat.mul_div_cancel' hd, ← direction, direction_scale hs,
      direction_nsmul, smul_comm]
  rw [← he, quotientDensity_nsmul, Z]

/-- A local constant value decides membership throughout a neighborhood. -/
lemma frontier_threshold_subset {S : Set Circle} {f : Circle → ℝ} (b : ℝ)
    (h : ∀ x ∉ S, ∀ᶠ y in 𝓝 x, f y = f x) :
    frontier {x | b < f x} ⊆ S := by
  intro x hx
  by_contra hxs
  let A := {x | b < f x}
  by_cases hh : b < f x
  · have hin : x ∈ interior A := mem_interior_iff_mem_nhds.mpr <| by
      filter_upwards [h x hxs] with y hy
      change b < f y
      rwa [hy]
    exact hx.2 hin
  · have hin : x ∈ interior Aᶜ := mem_interior_iff_mem_nhds.mpr <| by
      filter_upwards [h x hxs] with y hy
      change ¬ b < f y
      rwa [hy]
    have hfr : x ∈ frontier Aᶜ := by rwa [frontier_compl]
    exact hfr.2 hin

end
end Height.Work10
