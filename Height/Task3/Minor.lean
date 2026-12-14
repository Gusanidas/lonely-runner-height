module

public import Height.Design

/-! Full rank minors, including the minor of order zero. -/
public section
namespace Height.Work3
open Matrix Finset

variable {I J F : Type} [Fintype I] [Fintype J] [Field F]

omit [Fintype I] in
private theorem columns (A : Matrix I J F) :
    ∃ S : Finset J, S.card = A.rank ∧ (A.submatrix id (Subtype.val : S → J)).rank = A.rank := by
  classical
  obtain ⟨κ, f, hf, hsp, hli⟩ := exists_linearIndependent' F A.col
  let _ := Fintype.ofInjective f hf
  let S := univ.image f
  have hc : S.card = A.rank := by
    rw [card_image_of_injective _ hf, card_univ, rank_eq_finrank_span_cols, ← hsp,
      finrank_span_eq_card hli]
  refine ⟨S, hc, le_antisymm (rank_submatrix_le _ _ _) ?_⟩
  let g : κ → S := fun i => ⟨f i, mem_image_of_mem f (mem_univ i)⟩
  have h := rank_submatrix_le (A.submatrix id (Subtype.val : S → J)) id g
  change (A.submatrix id f).rank ≤ _ at h
  rwa [rank_eq_finrank_span_cols (A.submatrix id f),
    show (A.submatrix id f).col = A.col ∘ f from rfl, hsp, ← rank_eq_finrank_span_cols] at h

variable [DecidableEq J]

theorem fullMinor (A : Matrix I J F) :
    ∃ (S : Finset J) (g : S → I), S.card = A.rank ∧
      (A.submatrix g (Subtype.val : S → J)).det ≠ 0 := by
  classical
  obtain ⟨S, hS, hr⟩ := columns A
  let D := A.submatrix id (Subtype.val : S → J)
  obtain ⟨T, hT, ht⟩ := columns Dᵀ
  rw [rank_transpose, show D.rank = _ from hr] at hT ht
  let e : S ≃ T := Fintype.equivOfCardEq (by simp [hS, hT])
  refine ⟨S, fun i => (e i).val, hS, ?_⟩
  apply isUnit_iff_ne_zero.mp
  rw [← isUnit_iff_isUnit_det, ← mulVec_surjective_iff_isUnit, mulVec_surjective_iff_rank_eq_card]
  rw [← rank_transpose]
  have h := (Dᵀ.submatrix id (Subtype.val : T → I)).rank_submatrix (Equiv.refl _) e
  rw [ht, ← hS, ← Fintype.card_coe] at h
  exact h

theorem rankReal_le (A : Matrix I J ℚ) :
    (A.map (fun z => (z : ℝ))).rank ≤ A.rank := by
  obtain ⟨S, g, hc, hg⟩ := fullMinor (A.map (fun z => (z : ℝ)))
  have hd : (A.submatrix g (Subtype.val : S → J)).det ≠ 0 := by
    intro h
    apply hg
    have e := (Rat.castHom ℝ).map_det (A.submatrix g (Subtype.val : S → J))
    rw [h, map_zero] at e
    exact e.symm
  have h := A.rank_submatrix_le g (Subtype.val : S → J)
  rwa [rank_of_det_ne_zero hd, Fintype.card_coe, hc] at h

end Height.Work3
