module

public import Height.Round3
public import Height.Task9.Fractions

@[expose] public section

namespace Height.Work9

open Finset Translation Removal
open scoped Classical

noncomputable section

private lemma pairs_restrict {m t : ℕ} (q : Fin t → ℕ) (e : Fin m ↪ Fin t) :
    pairs (fun i => q (e i)) ≤ pairs q := by
  unfold pairs
  refine card_le_card_of_injOn (fun p : Fin m × Fin m => (e p.1, e p.2)) ?_ ?_
  · intro p hp
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hp).2⟩
  · intro p _ z _ h
    exact Prod.ext (e.injective (congrArg Prod.fst h)) (e.injective (congrArg Prod.snd h))

theorem split : SplitGoal := by
  intro n d M L k P W Q T B δ b v R hM hL hB hcard hk hP hQ hδ hbudget hrows
  let R' (i : Fin B.card) := normalize (R i)
  have hq (i : Fin B.card) : (R' i).q ≤ Q :=
    (Nat.le_of_dvd (R i).pos (normalize_dvd (R i))).trans (hrows i).2.1
  have hdiv (i : Fin B.card) : (R' i).q ∣ M :=
    (normalize_dvd (R i)).trans (hrows i).1
  obtain ⟨D, hD, hDM, hDbits, hpairs⟩ := dyadic_charge (fun i => (R' i).q)
    hM (fun i => (R' i).pos) hdiv (fun i => (hq i).trans hQ) hk hcard hP hδ hbudget
  let S (i : Fin B.card) := clearRow (R' i) hD
  have hSsize (i : Fin B.card) : size (S i).a ≤ D * W :=
    (clearRow_size (R' i) hD).trans
      (Nat.mul_le_mul_left D ((normalize_size (R i)).trans (hrows i).2.2.1))
  have hSforbid (i : Fin B.card) : (S i).forbid = Model.block (n+1) :=
    (hrows i).2.2.2.2
  have hSeqn (i : Fin B.card) :
      ((S i).q : ℤ) * (((D*L : ℕ) : ℤ) * ((v i).val : ℤ)) = dot (S i).a b := by
    have h := clearRow_eqn (R' i) hD b (normalize_eqn (R i) b (hrows i).2.2.2.1)
    simpa only [Nat.cast_mul, mul_assoc] using h
  let F := (univ.filter fun i => (S i).q = 1).image (fun i => (v i).val)
  have hF : F ⊆ B := by
    intro z hz
    obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    exact (v i).property
  let fixedIndex (i : ↥F) := v.symm ⟨i.val, hF i.property⟩
  have hfixed (i : ↥F) : (S (fixedIndex i)).q = 1 := by
    obtain ⟨j, hj, hv⟩ := mem_image.mp i.property
    have h : fixedIndex i = j := by
      apply v.injective
      exact Subtype.ext (by simpa [fixedIndex] using hv.symm)
    rw [h]
    exact (mem_filter.mp hj).2
  have hlabel (i : ↥F) : (v (fixedIndex i)).val = i.val := by simp [fixedIndex]
  let a (i : ↥F) := (S (fixedIndex i)).a
  let G := univ.filter (fun i : Fin B.card => (S i).q ≠ 1)
  let e : Fin G.card ↪ Fin B.card := G.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have heG (j : Fin G.card) : e j ∈ G := (G.equivFin.symm j).property
  have he_range (i : Fin B.card) (hi : i ∈ G) : ∃ j, e j = i :=
    ⟨G.equivFin ⟨i,hi⟩, congrArg Subtype.val (G.equivFin.symm_apply_apply ⟨i,hi⟩)⟩
  let U (j : Fin G.card) := S (e j)
  have hm : G.card ≤ k := (card_filter_le _ _).trans (by simpa using hcard)
  refine ⟨D, F, a, G.card, U, hD, hDM, hDbits, hF, ?_, hm, ?_, ?_, ?_⟩
  · intro i
    refine ⟨(S (fixedIndex i)).nz, hSsize _, ?_⟩
    simpa only [a, hfixed i, Nat.cast_one, one_mul, hlabel i] using hSeqn (fixedIndex i)
  · intro j
    have hn := (mem_filter.mp (heG j)).2
    exact ⟨by have := (S (e j)).pos; change 1 < (S (e j)).q; omega,
      clearRow_dvd (R' _) hD hDM (hdiv _), (Nat.div_le_self _ _).trans (hq _),
      clearRow_reduced (R' _) hD (normalize_reduced (R _)), hSsize _, hSforbid _⟩
  · exact (Nat.cast_le.mpr (pairs_restrict (fun i => (S i).q) e)).trans hpairs
  · have hphase (i : Fin B.card) (x : Torus d) :
        phase M (R i) x = phase (M/D) (S i) x :=
      (normalize_phase (R i) (hrows i).1 x).symm.trans
        (clearRow_phase (R' i) hD hDM (hdiv i) x).symm
    ext x
    change (∀ i, phase M (R i) x ∉ (R i).forbid) ↔
      (∀ i : ↥F, direction (a i) ((M/D) • x) ∉ Model.block (n+1)) ∧
      (∀ j, phase (M/D) (U j) x ∉ (U j).forbid)
    constructor
    · intro hx
      refine ⟨fun i => ?_, fun j => ?_⟩
      · have hi := hx (fixedIndex i)
        rw [hphase, phase_integral (hfixed i), (hrows (fixedIndex i)).2.2.2.2] at hi
        exact hi
      · simpa only [hphase, hSforbid, U, (hrows (e j)).2.2.2.2] using hx (e j)
    · rintro ⟨hf, hu⟩ i
      rw [hphase, (hrows i).2.2.2.2]
      by_cases h : (S i).q = 1
      · have hmem : (v i).val ∈ F := mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ _,h⟩, rfl⟩
        let j : ↥F := ⟨(v i).val,hmem⟩
        have hej : fixedIndex j = i := by
          apply v.injective
          exact Subtype.ext (hlabel j)
        rw [phase_integral h]
        simpa only [a, hej] using hf j
      · obtain ⟨j, hj⟩ := he_range i (mem_filter.mpr ⟨mem_univ _,h⟩)
        simpa only [U, hj, hSforbid] using hu j

end

end Height.Work9
