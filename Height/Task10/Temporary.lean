module

public import Height.Round3
public import Height.Task10.Density

@[expose] public section

/-! Temporary masks and the exceptional tail on the original torus. -/
namespace Height.Work10

open Filter Finset MeasureTheory Removal Translation Work8
open scoped Classical Topology
noncomputable section

variable {d m N M : ℕ} {R : Fin m → Row d}

private def profile (N : ℕ) (G : Grouping fun i => (R i).a) (j : Fin G.count)
    (y : Circle) : ℝ :=
  ∑ i ∈ G.members j, quotientDensity N (R i).q (R i).pos (G.coeff i • y)

private lemma profile_meas (N : ℕ) (G : Grouping fun i => (R i).a) (j : Fin G.count) :
    Measurable (profile N G j) :=
  Finset.measurable_sum _ fun i _ =>
    (quotientDensity_measurable N (R i).pos).comp (continuous_zsmul _).measurable

private def profileEnds (N : ℕ) (G : Grouping fun i => (R i).a) (j : Fin G.count) :
    Finset Circle :=
  (G.members j).biUnion fun i => pullEnds (G.coeff i) (G.coeff_ne i) (quotientEnds N (R i).q)

private lemma profile_frontier (N : ℕ) (G : Grouping fun i => (R i).a) (j : Fin G.count) :
    frontier {y | 1000 < profile N G j y} ⊆ (profileEnds N G j : Set Circle) := by
  refine frontier_threshold_subset 1000 fun y hy => ?_
  have hloc (i : Fin m) (hi : i ∈ G.members j) : ∀ᶠ t in 𝓝 y,
      quotientDensity N (R i).q (R i).pos (G.coeff i • t) =
        quotientDensity N (R i).q (R i).pos (G.coeff i • y) := by
    have hn : G.coeff i • y ∉ quotientEnds N (R i).q := fun hm =>
      hy (mem_biUnion.mpr ⟨i, hi, mem_pullEnds (G.coeff_ne i) hm⟩)
    have hz := quotientDensity_local (R i).pos hn
    exact ((continuous_zsmul (G.coeff i)).continuousAt (x := y)).eventually hz
  filter_upwards [(G.members j).eventually_all.mpr hloc] with t ht
  exact sum_congr rfl ht

private def masks (N : ℕ) (G : Grouping fun i => (R i).a) : Masks d where
  m := G.count
  rows j := {
    a := G.rep j
    nz := primitive_ne_zero (G.prim j)
    q := 1
    pos := by decide
    forbid := {y | 1000 < profile N G j y}
    measurable := measurableSet_lt measurable_const (profile_meas N G j)
    ends := profileEnds N G j
    boundary := profile_frontier N G j }
  integral _ := rfl

private lemma masks_cost (N : ℕ) (G : Grouping fun i => (R i).a) {Q W : ℕ}
    (hq : ∀ i, (R i).q ≤ Q) (hsize : ∀ i, size (R i).a ≤ W) :
    (masks N G).cost ≤ 4*m*Q*W := by
  change (∑ j, (profileEnds N G j).card * size (G.rep j)) ≤ _
  calc
    _ ≤ ∑ j, ∑ i ∈ G.members j, 4 * (R i).q * size (R i).a := by
      apply sum_le_sum
      intro j _
      have hc : (profileEnds N G j).card ≤ ∑ i ∈ G.members j, 2 * (G.coeff i).natAbs := by
        apply card_biUnion_le.trans
        exact sum_le_sum fun i _ => (pullEnds_card _ _).trans
          (Nat.mul_le_mul_right _ (quotientEnds_card _ _))
      apply (Nat.mul_le_mul_right _ hc).trans
      rw [sum_mul]
      apply sum_le_sum
      intro i hi
      have hscale := size_scale (G.scale i)
      rw [G.mem_members.mp hi] at hscale
      rw [mul_assoc (2 : ℕ), ← hscale]
      exact Nat.mul_le_mul_right _ (by have := (R i).pos; omega)
    _ = ∑ i, 4 * (R i).q * size (R i).a := G.sum_members _
    _ ≤ ∑ _i : Fin m, 4 * Q * W :=
      sum_le_sum fun i _ => Nat.mul_le_mul (Nat.mul_le_mul_left _ (hq i)) (hsize i)
    _ = _ := by simp [mul_left_comm, mul_comm]

private lemma integral_transport {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {φ : X → Y} {f : Y → ℝ}
    (hp : MeasurePreserving φ μ ν) (hf : Measurable f) :
    (∫ x, f (φ x) ∂μ) = ∫ y, f y ∂ν := by
  rw [← hp.map_eq, integral_map hp.measurable.aemeasurable hf.aestronglyMeasurable]

private lemma mass_mul_le_integral {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] {S : Set X} (hS : MeasurableSet S) {f : X → ℝ}
    (hf : Integrable f μ) (hn : ∀ x, 0 ≤ f x) {b : ℝ} (hb : ∀ x ∈ S, b ≤ f x) :
    μ.real S * b ≤ ∫ x, f x ∂μ := by
  have h := integral_mono ((integrable_const b).indicator hS) hf (fun x => by
    by_cases hx : x ∈ S
    · simpa [hx] using hb x hx
    · simpa [hx] using hn x)
  simpa [integral_indicator_const b hS] using h

private lemma cross_pointwise {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ℝ)
    (hn : ∀ j, 0 ≤ f j) (hf : ∀ j, f j ≤ 1000)
    (ht : 2000 < ∑ j, f j) :
    2*1000^2 < ∑ j, ∑ k, if j = k then 0 else f j * f k := by
  let T := ∑ j, f j
  have hsum (j : ι) :
      (∑ k, if j = k then 0 else f j * f k) = f j * (T - f j) := by
    calc
      _ = ∑ k, (f j * f k - if j = k then f j * f k else 0) := by
        exact sum_congr rfl fun k _ => by split <;> simp_all
      _ = _ := by rw [sum_sub_distrib, ← mul_sum]; simp [T, mul_sub]
  simp_rw [hsum]
  have hle : T * (T-1000) ≤ ∑ j, f j * (T - f j) := by
    rw [show T * (T-1000) = ∑ j, f j * (T-1000) from sum_mul univ f (T-1000)]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (by linarith [hf j]) (hn j)
  apply lt_of_lt_of_le _ hle
  have hT : 2000 < T := ht
  calc
    _ = (2000:ℝ)*1000 := by norm_num
    _ < T*1000 := mul_lt_mul_of_pos_right hT (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)

theorem temporary : TemporaryGoal := by
  intro n M d m Q W R u hn hM hu hm hR
  let N := n+1
  have hN : 4 ≤ N := by dsimp [N]; omega
  have hNp : 0 < (N:ℝ) := by exact_mod_cast (show 0 < N by omega)
  let G := grouping (fun i => (R i).a) (fun i => (R i).nz)
  let P := masks N G
  let f (j : Fin G.count) (x : Torus d) := ∑ i ∈ G.members j, Z N M (R i) x
  let mean (j : Fin G.count) := ∫ x, f j x
  have hf_meas (j) : Measurable (f j) :=
    Finset.measurable_sum _ (fun i _ => Z_measurable (R i))
  have hf_nonneg (j) (x) : 0 ≤ f j x := sum_nonneg fun i _ => (Z_range (R i) x).1
  have hf_bound (j) (x) : f j x ≤ m := by
    calc
      _ ≤ ∑ _i ∈ G.members j, (1:ℝ) := sum_le_sum fun i _ => (Z_range (R i) x).2
      _ ≤ _ := by simpa using (show ((G.members j).card : ℝ) ≤ m by
        exact_mod_cast ((card_le_univ (G.members j)).trans_eq (Fintype.card_fin m)))
  have hf_int (j) : Integrable (f j) := Integrable.of_bound (hf_meas j).aestronglyMeasurable
    (m:ℝ) (ae_of_all _ fun x => by simpa [abs_of_nonneg (hf_nonneg j x)] using hf_bound j x)
  have hcomp (j) (x) : f j x = profile N G j (phase M (P.rows j) x) := by
    apply sum_congr rfl
    intro i hi
    have he := G.mem_members.mp hi
    rw [Z_through_primitive (G.scale i) (hR i).2.1, he, phase_integral (P.integral j)]
    rfl
  have htotal (x : Torus d) : (∑ j, f j x) = ∑ i, Z N M (R i) x := G.sum_members _
  have hm_nonneg (j) : 0 ≤ mean j := integral_nonneg (hf_nonneg j)
  have hmeans : (∑ j, mean j) ≤ 2*u := by
    calc
      _ = ∫ x : Torus d, ∑ i, Z N M (R i) x := by
        simp only [← htotal, mean, integral_finsetSum _ (fun j _ => hf_int j)]
      _ = ∑ _i : Fin m, 2 / (N:ℝ) := by
        rw [integral_finsetSum _ (fun i _ => ?_)]
        · exact sum_congr rfl fun i _ => Z_mean (R i) hN hM (hR i).2.1
        · exact Integrable.of_bound (Z_measurable (R i)).aestronglyMeasurable 1
            (ae_of_all _ fun x => by
              simpa [abs_of_nonneg (Z_range (R i) x).1] using (Z_range (R i) x).2)
      _ ≤ _ := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_div_assoc]
        rw [div_le_iff₀ hNp]
        dsimp [N]
        push_cast
        nlinarith only [hm]
  have hdiv (j : Fin G.count) : (P.rows j).q ∣ M := by rw [P.integral j]; exact one_dvd M
  have hphase_uniform (j : Fin G.count) :
      MeasurePreserving (phase M (P.rows j)) volume volume := by
    have he : phase M (P.rows j) =
        (fun y : Circle => (M : ℤ) • y) ∘ direction (G.rep j) := by
      funext x
      rw [phase_integral (P.integral j), direction_nsmul]
      change M • direction (G.rep j) x = (M : ℤ) • direction (G.rep j) x
      rw [natCast_zsmul]
    rw [he]
    exact (Measure.measurePreserving_zsmul volume
      (show (M : ℤ) ≠ 0 by exact_mod_cast hM.ne')).comp (primitive_direction_uniform (G.prim j))
  have hphase_mean (j) : mean j = ∫ y, profile N G j y := by
    simp only [mean, hcomp j]
    exact integral_transport (hphase_uniform j) (profile_meas N G j)
  refine ⟨P, ?_, masks_cost N G (fun i => (hR i).2.2.1) (fun i => (hR i).2.2.2.2.1), ?_⟩
  · have hwidth (j : Fin G.count) : volume.real (P.rows j).forbid * 1000 ≤ mean j := by
      rw [hphase_mean]
      have hpInt : Integrable (profile N G j) := by
        apply Integrable.of_bound (profile_meas N G j).aestronglyMeasurable (m:ℝ)
        exact ae_of_all _ fun y => by
          have hn : 0 ≤ profile N G j y :=
            sum_nonneg fun i _ => (quotientDensity_range N (R i).pos _).1
          rw [Real.norm_eq_abs, abs_of_nonneg hn]
          calc
            _ ≤ ∑ _i ∈ G.members j, (1:ℝ) :=
              sum_le_sum fun i _ => (quotientDensity_range N (R i).pos _).2
            _ ≤ _ := by simpa using (show ((G.members j).card : ℝ) ≤ m by
              exact_mod_cast ((card_le_univ (G.members j)).trans_eq (Fintype.card_fin m)))
      refine mass_mul_le_integral (P.rows j).measurable hpInt ?_ (fun _ hy => le_of_lt hy)
      intro y
      exact sum_nonneg fun i _ => (quotientDensity_range N (R i).pos _).1
    change (∑ j : Fin G.count, volume.real (P.rows j).forbid) ≤ _
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 1000), sum_mul]
    exact (sum_le_sum fun j _ => hwidth j).trans hmeans
  · let cross (j k : Fin G.count) (x : Torus d) := if j = k then 0 else f j x * f k x
    let E : Set (Torus d) := {x ∈ formalSet M P.rows | 2000 < ∑ i, Z N M (R i) x}
    have hE : MeasurableSet E := by
      change MeasurableSet (formalSet M P.rows ∩ {x : Torus d | 2000 < ∑ i, Z N M (R i) x})
      exact (Work2.formal_meas M P.rows).inter (measurableSet_lt measurable_const
        (Finset.measurable_sum univ (fun i _ => Z_measurable (N := N) (M := M) (R i))))
    have hcross (j k) : Integrable (cross j k) := by
      by_cases he : j = k
      · simp [cross, he]
      · rw [show cross j k = fun x => f j x * f k x by funext x; simp [cross, he]]
        have hfm : Measurable (fun x => f j x * f k x) := (hf_meas j).mul (hf_meas k)
        refine Integrable.of_bound hfm.aestronglyMeasurable ((m:ℝ)*(m:ℝ)) ?_
        exact ae_of_all _ fun x => by
          simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf_nonneg _ _)]
          exact mul_le_mul (hf_bound j x) (hf_bound k x) (hf_nonneg k x) (Nat.cast_nonneg m)
    have hcross_mean (j k) : (∫ x, cross j k x) ≤ mean j * mean k := by
      by_cases he : j = k
      · simpa [cross, he] using mul_nonneg (hm_nonneg j) (hm_nonneg k)
      · rw [show cross j k = fun x => profile N G j (phase M (P.rows j) x) *
            profile N G k (phase M (P.rows k) x) by funext x; simp [cross, he, hcomp]]
        rw [hphase_mean j, hphase_mean k, ← integral_prod_mul]
        exact (integral_transport (joint_uniform (P.rows j) (P.rows k) hM (hdiv j) (hdiv k)
          (G.transv j k he)) ((profile_meas N G j).comp measurable_fst |>.mul
            ((profile_meas N G k).comp measurable_snd))).le
    have hmass := mass_mul_le_integral hE
      (f := fun x => ∑ j, ∑ k, cross j k x)
      (integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => hcross j k)
      (fun x => sum_nonneg fun j _ => sum_nonneg fun k _ => by
        dsimp [cross]
        split
        · exact le_rfl
        · exact mul_nonneg (hf_nonneg j x) (hf_nonneg k x)) (b := 2*1000^2) (fun x hx => by
        dsimp only [cross]
        apply le_of_lt
        apply cross_pointwise (f := fun j => f j x) (fun j => hf_nonneg j x) _ _
        · intro j
          rw [hcomp]
          exact not_lt.mp (hx.1 j)
        · rw [htotal]
          exact hx.2)
    have hi : (∫ x, ∑ j, ∑ k, cross j k x) ≤ (2*u)^2 := by
      rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ fun k _ => hcross j k)]
      simp_rw [integral_finsetSum _ (fun k _ => hcross _ k)]
      calc
        _ ≤ ∑ j, ∑ k, mean j * mean k := sum_le_sum fun j _ => sum_le_sum fun k _ => hcross_mean j k
        _ = (∑ j, mean j)^2 := by rw [pow_two, sum_mul]; simp_rw [mul_sum]
        _ ≤ _ := pow_le_pow_left₀ (sum_nonneg fun j _ => hm_nonneg j) hmeans _
    change volume.real E ≤ _
    have hh := hmass.trans hi
    rw [le_div_iff₀ (by norm_num : 0 < (1000:ℝ)^2)]
    nlinarith only [hh]

end
end Height.Work10
