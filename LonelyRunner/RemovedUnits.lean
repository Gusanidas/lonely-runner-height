module

public import LonelyRunner.RatioGraph

@[expose] public section

namespace LonelyRunner
open Finset

def trimmedEdges (G : SpeedEdges) (F : ℕ → ℕ × ℕ) (N : ℕ × ℕ → ℕ × ℕ) :=
  G.filter (fun z => 2^54 < (N z).1*(N z).2 ∨ (F z.1 ≠ (1,1) ∧ F z.2 ≠ (1,1)))

/-- Across every class with small product through 2^54, all unit-incident deletions
together cost at most one edge for each vertex on the other side. -/
theorem removed_unit_edges {G L R F N U V S} (H : RatioGeometry G L R F N U V S) :
    (G \ trimmedEdges G F N).card ≤ L.card+R.card := by
  classical
  let T := G.filter (fun z => (N z).1*(N z).2 ≤ 2^54)
  let A := T.filter (fun z => F z.2=(1,1))
  let B := T.filter (fun z => F z.1=(1,1))
  have hT (z : ℕ × ℕ) (hz : z ∈ T) := Finset.mem_filter.mp hz
  have HC (z : ℕ × ℕ) (hz : z ∈ T) (z' : ℕ × ℕ) (hz' : z' ∈ T) :
      quotientHeight (N z) (N z') ≤ 2^108 := by
    have H₁ := H.small z (hT z hz).1; have H₂ := H.small z' (hT z' hz').1
    exact (small_product_class H₁.1 H₁.2.1 H₂.1 H₂.2.1 (hT z hz).2 (hT z' hz').2).trans_eq (by norm_num)
  have hc := H.classSeparation (Finset.filter_subset _ G : T ⊆ G) (by decide : 108 ≤ 109) HC
  have ha : A.card ≤ L.card := Finset.card_le_card_of_injOn Prod.fst
    (fun z hz => (Finset.mem_product.mp (H.subset (hT z (Finset.mem_filter.mp hz).1).1)).1)
    (fun z hz z' hz' hf => by
      by_contra hn
      obtain ⟨he,h₁⟩ := Finset.mem_filter.mp hz; obtain ⟨he',h₂⟩ := Finset.mem_filter.mp hz'
      have H' := hc.1 z.1 z (Finset.mem_filter.mpr ⟨he,rfl⟩) z' (Finset.mem_filter.mpr ⟨he',hf.symm⟩) hn
      simp only [h₁,h₂] at H'; norm_num [quotientHeight,ratioHeight] at H')
  have hb : B.card ≤ R.card := Finset.card_le_card_of_injOn Prod.snd
    (fun z hz => (Finset.mem_product.mp (H.subset (hT z (Finset.mem_filter.mp hz).1).1)).2)
    (fun z hz z' hz' hf => by
      by_contra hn
      obtain ⟨he,h₁⟩ := Finset.mem_filter.mp hz; obtain ⟨he',h₂⟩ := Finset.mem_filter.mp hz'
      have H' := hc.2 z.2 z (Finset.mem_filter.mpr ⟨he,rfl⟩) z' (Finset.mem_filter.mpr ⟨he',hf.symm⟩) hn
      simp only [h₁,h₂] at H'; norm_num [quotientHeight,ratioHeight] at H')
  have hsub : G \ trimmedEdges G F N ⊆ A ∪ B := by
    intro z hz
    obtain ⟨hg,ho⟩ := Finset.mem_sdiff.mp hz
    have hx : ¬(2^54 < (N z).1*(N z).2 ∨ F z.1≠(1,1) ∧ F z.2≠(1,1)) := fun h => ho (Finset.mem_filter.mpr ⟨hg,h⟩)
    have ht : z ∈ T := Finset.mem_filter.mpr ⟨hg,le_of_not_gt (fun h => hx (.inl h))⟩
    by_cases h : F z.2=(1,1)
    · exact Finset.mem_union_left B (Finset.mem_filter.mpr ⟨ht,h⟩)
    · exact Finset.mem_union_right A (Finset.mem_filter.mpr ⟨ht,Classical.byContradiction (fun he => hx (.inr ⟨he,h⟩))⟩)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (Nat.add_le_add ha hb))

end LonelyRunner
