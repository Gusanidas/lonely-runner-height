module

public import LonelyRunner.GraphProbabilities
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

namespace LonelyRunner

open Finset

/-- All valuation levels attained by the two vertex classes. -/
def valuationLevels (p : ℕ) (L R : Finset ℕ) := (L ∪ R).image (fun n => n.factorization p)

def valuationFiber (p : ℕ) (L : Finset ℕ) (i : ℕ) := L.filter (fun n => n.factorization p=i)

noncomputable def vertexMass (p : ℕ) (L : Finset ℕ) (i : ℕ) : ℝ := (valuationFiber p L i).card/(L.card:ℝ)

noncomputable def edgeMass (p : ℕ) (E : Finset (ℕ × ℕ)) (L R : Finset ℕ) (i j : ℕ) : ℝ :=
  (rectangleEdges E (valuationFiber p L i) (valuationFiber p R j)).card / ((rectangleEdges E L R).card:ℝ)

theorem vertexMass_nonneg (p : ℕ) (L : Finset ℕ) (i : ℕ) : 0 ≤ vertexMass p L i := by
  dsimp [vertexMass]; positivity

theorem vertexMass_sum {p : ℕ} {S L : Finset ℕ} (hL : L.Nonempty) (hf : ∀ n ∈ L, n.factorization p ∈ S) :
    ∑ i ∈ S, vertexMass p L i=1 := by
  have H := Finset.card_eq_sum_card_fiberwise (s := L) (t := S) (f := fun n => n.factorization p) (fun {n} hn => hf n hn)
  unfold vertexMass; rw [← Finset.sum_div,← Nat.cast_sum]
  change ((∑ i ∈ S, (L.filter (fun n => n.factorization p=i)).card:ℕ):ℝ)/(L.card:ℝ)=1
  rw [← H,div_self (by exact_mod_cast (Finset.card_pos.mpr hL).ne')]

private theorem filtered_edges (E : Finset (ℕ × ℕ)) (L R : Finset ℕ) (P Q : ℕ → Prop) [DecidablePred P] [DecidablePred Q] :
    rectangleEdges E (L.filter P) (R.filter Q) = (rectangleEdges E L R).filter (fun x => P x.1 ∧ Q x.2) := by
  ext x; simp only [rectangleEdges,Finset.mem_inter,Finset.mem_product,Finset.mem_filter]; tauto

theorem edgeMass_sum_cells (p : ℕ) (E : Finset (ℕ × ℕ)) (L R I J : Finset ℕ) :
    (∑ i ∈ I, ∑ j ∈ J, edgeMass p E L R i j) =
    (rectangleEdges E (L.filter (fun n => n.factorization p ∈ I)) (R.filter (fun n => n.factorization p ∈ J))).card /
      ((rectangleEdges E L R).card:ℝ) := by
  let G := rectangleEdges E L R
  let tag (x : ℕ × ℕ) := (x.1.factorization p,x.2.factorization p)
  have he (i j : ℕ) : rectangleEdges E (valuationFiber p L i) (valuationFiber p R j) =
      G.filter (fun x => tag x=(i,j)) := by
    rw [valuationFiber,valuationFiber,filtered_edges]; ext x
    simp only [G,tag,Prod.mk.injEq,Finset.mem_filter]
  have H := Finset.sum_card_fiberwise_eq_card_filter G (I ×ˢ J) tag
  rw [Finset.sum_product] at H
  have hf : rectangleEdges E (L.filter (fun n => n.factorization p ∈ I)) (R.filter (fun n => n.factorization p ∈ J)) =
      G.filter (fun x => tag x ∈ I ×ˢ J) := by
    rw [filtered_edges]; ext x; simp only [G,tag,Finset.mem_product,Finset.mem_filter]
  simp only [edgeMass,he,← Finset.sum_div,← Nat.cast_sum]
  rw [H,hf]

theorem edgeMass_sum {p : ℕ} {E : Finset (ℕ × ℕ)} {L R : Finset ℕ} (he : (rectangleEdges E L R).Nonempty) :
    ∑ i ∈ valuationLevels p L R, ∑ j ∈ valuationLevels p L R, edgeMass p E L R i j = 1 := by
  rw [edgeMass_sum_cells,valuationLevels,Finset.filter_eq_self.mpr (fun n (h : n ∈ L) => Finset.mem_image_of_mem (fun v : ℕ => v.factorization p) (Finset.mem_union_left R h)),
    Finset.filter_eq_self.mpr (fun n (h : n ∈ R) => Finset.mem_image_of_mem (fun v : ℕ => v.factorization p) (Finset.mem_union_right L h))]
  exact div_self (by exact_mod_cast (Finset.card_pos.mpr he).ne')

private theorem complementMass {p : ℕ} {L S : Finset ℕ} (hL : L.Nonempty) (hf : ∀ n ∈ L,n.factorization p ∈ S) (k : ℕ) :
    ((L.filter (fun n => n.factorization p ∈ S.erase k)).card:ℝ)/L.card = 1-vertexMass p L k := by
  have heq : L.filter (fun n => n.factorization p ∈ S.erase k) = L.filter (fun n => n.factorization p ≠ k) := by
    ext n; simp only [Finset.mem_filter,Finset.mem_erase]; exact ⟨fun h => ⟨h.1,h.2.1⟩,fun h => ⟨h.1,h.2,hf n h.1⟩⟩
  have H := Finset.card_filter_add_card_filter_not (s := L) (p := fun n => n.factorization p=k)
  have H' : ((L.filter (fun n => n.factorization p=k)).card:ℝ)+(L.filter (fun n => n.factorization p ≠ k)).card=L.card := by exact_mod_cast H
  rw [heq,vertexMass,valuationFiber]
  field_simp [show (L.card:ℝ) ≠ 0 by exact_mod_cast (Finset.card_pos.mpr hL).ne']; linarith

/-- The non-reference cells satisfy both the relative quality and the absolute-density estimate. -/
theorem valuation_outside_bounds {p k : ℕ} {E : Finset (ℕ × ℕ)} {L R : Finset ℕ} (he : (rectangleEdges E L R).Nonempty)
    (hfree : ∀ U ⊆ L, ∀ T ⊆ R, (rectangleEdges E U T).card^40*(L.card*R.card)^28 ≤
      (rectangleEdges E L R).card^40*(U.card*T.card)^28) :
    let S := (valuationLevels p L R).erase k
    let m := ∑ i ∈ S, ∑ j ∈ S,edgeMass p E L R i j
    let u := (1-vertexMass p L k)*(1-vertexMass p R k)
    m ≤ u^(7/10:ℝ) ∧ ((rectangleEdges E L R).card/((L.card:ℝ)*R.card))*m ≤ u := by
  let S := valuationLevels p L R
  let U := L.filter (fun n => n.factorization p ∈ S.erase k)
  let T := R.filter (fun n => n.factorization p ∈ S.erase k)
  obtain ⟨e,he'⟩ := he
  have H := Finset.mem_product.mp (Finset.mem_inter.mp he').2
  have hL : L.Nonempty := ⟨_,H.1⟩; have hR : R.Nonempty := ⟨_,H.2⟩
  have hU := complementMass hL (S := S) (p := p) (fun n hn => Finset.mem_image_of_mem _ (Finset.mem_union_left R hn)) k
  have hT := complementMass hR (S := S) (p := p) (fun n hn => Finset.mem_image_of_mem _ (Finset.mem_union_right L hn)) k
  dsimp only
  rw [edgeMass_sum_cells,← hU,← hT]
  constructor
  · have H := valuation_probability_bound (m := 1) (Finset.card_pos.mpr ⟨e,he'⟩) (Finset.card_pos.mpr hL) (Finset.card_pos.mpr hR)
      (by decide) (by simpa using hfree U (Finset.filter_subset _ _) T (Finset.filter_subset _ _))
    simpa [U,T] using H
  · exact rectangle_probability_bound _ _ _ _ _ ⟨e,he'⟩

end LonelyRunner
