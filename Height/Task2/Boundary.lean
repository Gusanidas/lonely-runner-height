module

public import Height.Task2.Product
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
Change of the avoidance event under a fixed shift. We use the actual
one-dimensional marginals of the rows with endpoints. Their uniformity follows
from the short-relation check. The crossing inclusion holds at every time.
-/

@[expose] public section
noncomputable section
namespace Height.Work2
open MeasureTheory Finset Real
open scoped ComplexConjugate
local notation "𝕋" => UnitAddCircle

variable {d m M : ℕ}

lemma crosses {s : Set 𝕋} {x u : 𝕋} (h : ¬ (x ∈ s ↔ x + u ∈ s)) :
    ∃ y ∈ frontier s, dist x y ≤ ‖u‖ := by
  obtain ⟨r, hr, he⟩ : ∃ r : ℝ, (r : 𝕋) = u ∧ |r| = ‖u‖ := by
    induction u using QuotientAddGroup.induction_on with
    | _ t =>
      refine ⟨t - round t, ?_, UnitAddCircle.norm_eq.symm⟩
      have hz : ((round t : ℝ) : 𝕋) = 0 :=
        (AddCircle.coe_eq_zero_iff 1).mpr ⟨round t, by simp⟩
      rw [AddCircle.coe_sub, hz, sub_zero]
  let A := (fun t : ℝ => x + (t : 𝕋)) '' Set.Icc (-‖u‖) ‖u‖
  have hx : x ∈ A := ⟨0, abs_le.mp (by simp), by simp⟩
  have hy : x + u ∈ A := ⟨r, abs_le.mp he.le, by simp [hr]⟩
  by_contra! hn
  have hs : A ⊆ interior s ∪ interior sᶜ := by
    rintro _ ⟨t, ht, rfl⟩
    rw [← compl_frontier_eq_union_interior]
    intro hm
    have ht' := abs_le.mpr ht
    have hu : ‖u‖ ≤ |(1:ℝ)| / 2 := AddCircle.norm_le_half_period 1 one_ne_zero
    apply (hn _ hm).not_ge
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg,
      (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr (ht'.trans hu)]
    exact ht'
  have hc : IsPreconnected A :=
    isPreconnected_Icc.image _ (continuous_const.add (AddCircle.continuous_mk' 1)).continuousOn
  have hd : Disjoint (interior s) (interior sᶜ) :=
    Disjoint.mono interior_subset interior_subset disjoint_compl_right
  rcases hc.subset_or_subset isOpen_interior isOpen_interior hd hs with h'|h'
  · exact h (iff_of_true (interior_subset (h' hx)) (interior_subset (h' hy)))
  · exact h (iff_of_false (interior_subset (h' hx)) (interior_subset (h' hy)))

@[fun_prop] lemma phase_cont (M : ℕ) (r : Row d) : Continuous (phase M r) := by
  unfold phase
  fun_prop

lemma phase_add (M : ℕ) (r : Row d) (x y : Torus d) :
    phase M r (x + y) = phase M r x + phase M r y := by
  simp only [phase, Pi.add_apply, smul_add, sum_add_distrib]

lemma formal_meas (M : ℕ) (R : Fin m → Row d) : MeasurableSet (formalSet M R) := by
  unfold formalSet
  simp only [Set.ofPred_forall]
  exact MeasurableSet.iInter fun j => ((R j).measurable.preimage (phase_cont M _).measurable).compl

lemma actual_meas (b : Vec d) (M : ℕ) (R : Fin m → Row d) :
    MeasurableSet (actualSet b M R) := (formal_meas _ _).preimage (orbit_cont b).measurable

lemma size_le {a : Vec d} {K : ℕ} : size a ≤ K ↔ ∀ i, (a i).natAbs ≤ K := by
  simp [size, Finset.sup_le_iff]

lemma cost_pos (R : Fin m → Row d) : 0 < cost R := by unfold cost; omega

lemma row_size (R : Fin m → Row d) (j : Fin m) (he : (R j).ends.Nonempty) :
    size (R j).a ≤ cost R := by
  have h := single_le_sum (f := fun i => (R i).ends.card * size (R i).a)
    (fun _ _ => Nat.zero_le _) (mem_univ j)
  exact (Nat.le_mul_of_pos_left _ (card_pos.mpr he)).trans (h.trans (Nat.le_add_left _ _))

lemma phase_bound (M : ℕ) (r : Row d) (z : Torus d) :
    ‖phase M r z‖ ≤ M * (size r.a : ℝ) * ∑ i, ‖z i‖ := by
  unfold phase
  refine norm_nsmul_le.trans ?_
  rw [mul_assoc, Finset.mul_sum]
  refine mul_le_mul (by exact_mod_cast Nat.div_le_self M r.q) ((norm_sum_le _ _).trans ?_)
    (norm_nonneg _) (by positivity)
  refine sum_le_sum fun i _ => (norm_zsmul_le _ _).trans ?_
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [Int.norm_eq_abs]
  have h := size_le.mp (le_refl (size r.a)) i
  exact_mod_cast (show |r.a i| ≤ (size r.a : ℤ) by rw [← Int.natCast_natAbs]; exact_mod_cast h)

lemma phase_uniform {b : Vec d} (hM : 0 < M) {r : Row d} (hr : r.q ∣ M)
    (hf : FreeTo b (size r.a)) :
    MeasurePreserving (fun t => phase M r (orbit b t)) volume volume := by
  have hq := Nat.div_pos (Nat.le_of_dvd hM hr) r.pos
  have hd : dot r.a b ≠ 0 := fun he => r.nz (hf _ le_rfl he)
  simp only [phase, pairing]
  simpa only [natCast_zsmul, Function.comp_def] using!
    ((Measure.measurePreserving_zsmul (volume : Measure 𝕋)
      (show ((M / r.q : ℕ) : ℤ) ≠ 0 by omega)).comp
      (Measure.measurePreserving_zsmul volume hd))

lemma ball_bound (y : 𝕋) {r : ℝ} (hr : 0 ≤ r) :
    volume.real (Metric.closedBall y r) ≤ 2 * r := by
  rw [measureReal_def, AddCircle.volume_closedBall, ENNReal.toReal_ofReal (by positivity)]
  exact min_le_right _ _

def moved (b : Vec d) (S : Set (Torus d)) (z : Torus d) := {t | orbit b t + z ∈ S}

lemma change_bound {b : Vec d} {R : Fin m → Row d} (hM : 0 < M)
    (hq : ∀ j, (R j).q ∣ M) (hf : FreeTo b (cost R)) (B : Set 𝕋) (z : Torus d) :
    |volume.real (actualSet b M R ∩ B) - volume.real (moved b (formalSet M R) z ∩ B)| ≤
      (2 * M * (cost R : ℝ)) * ∑ i, ‖z i‖ := by
  let A (j : Fin m) (y : 𝕋) := (fun t => phase M (R j) (orbit b t)) ⁻¹'
    Metric.closedBall y ‖phase M (R j) z‖
  let E := ⋃ j, ⋃ y ∈ (R j).ends, A j y
  have he {t : 𝕋} (ht : t ∉ E) :
      t ∈ actualSet b M R ∩ B ↔ t ∈ moved b (formalSet M R) z ∩ B := by
    refine and_congr_left' (forall_congr' fun j => not_congr ?_)
    rw [phase_add]
    by_contra hn
    obtain ⟨y, hy, hdist⟩ := crosses hn
    exact ht (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion₂.mpr ⟨y, (R j).boundary hy, hdist⟩⟩)
  have hE : volume.real E ≤ (2 * M * (cost R : ℝ)) * ∑ i, ‖z i‖ := by
    refine (measureReal_iUnion_fintype_le _).trans ?_
    calc
      _ ≤ ∑ j, (2 * M * ((R j).ends.card * (size (R j).a : ℝ))) * ∑ i, ‖z i‖ := by
        refine sum_le_sum fun j _ => (measureReal_biUnion_finset_le _ _).trans ?_
        calc
          _ ≤ ∑ _y ∈ (R j).ends, 2 * (M * (size (R j).a : ℝ) * ∑ i, ‖z i‖) := by
            refine sum_le_sum fun y hy => ?_
            have hu := phase_uniform (b := b) hM (hq j) (fun a ha =>
              hf a (ha.trans (row_size R j ⟨y, hy⟩)))
            unfold A
            rw [hu.measureReal_preimage measurableSet_closedBall.nullMeasurableSet]
            exact (ball_bound _ (norm_nonneg _)).trans
              (mul_le_mul_of_nonneg_left (phase_bound _ _ _) (by norm_num))
          _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        unfold cost
        push_cast
        gcongr
        linarith
  apply le_trans _ hE
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add']
    refine le_trans (measureReal_mono ?_) (measureReal_union_le _ E)
    exact fun t ht => or_iff_not_imp_right.mpr fun hn => (he hn).mp ht
  · rw [sub_le_iff_le_add']
    refine le_trans (measureReal_mono ?_) (measureReal_union_le _ E)
    exact fun t ht => or_iff_not_imp_right.mpr fun hn => (he hn).mpr ht

end Height.Work2
