module

public import LonelyRunner.DenseLayer
public import LonelyRunner.ValuationGraph

@[expose] public section

open MeasureTheory Set

namespace LonelyRunner

noncomputable def upperEdges (V W : Finset ℕ) (t : ℝ) :=
  (speedPairs W).filter fun p => t ≤ denseWeight V p

/-- The selected threshold graph contains both orientations of each qualifying pair. -/
noncomputable def thresholdEdges (V W : Finset ℕ) (t : ℝ) :=
  let U := upperEdges V W t
  U ∪ U.map (Equiv.prodComm ℕ ℕ).toEmbedding

private theorem thresholdEdges_mem {V W : Finset ℕ} {t : ℝ} {p : ℕ × ℕ}
    (hp : p ∈ thresholdEdges V W t) : p ∈ W ×ˢ W := by
  rcases Finset.mem_union.mp hp with h | h
  · exact (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
  · obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp h
    have H := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    exact Finset.mem_product.mpr ⟨H.2,H.1⟩

private theorem thresholdEdges_card (V W : Finset ℕ) (t : ℝ) :
    (thresholdEdges V W t).card = 2*(upperEdges V W t).card := by
  let U := upperEdges V W t
  have hlt {p : ℕ × ℕ} (h : p ∈ U) : p.1 < p.2 := (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
  have hd : Disjoint U (U.map (Equiv.prodComm ℕ ℕ).toEmbedding) := by
    apply Finset.disjoint_left.mpr
    intro p hp h
    obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp h
    exact (not_lt_of_ge (hlt hq).le) (hlt hp)
  change (U ∪ U.map _).card = 2*U.card
  rw [Finset.card_union_of_disjoint hd, Finset.card_map, two_mul]

/-- At every positive threshold the analytic density is precisely the edge density
of the finite bipartite graph, with the original vertex count in the denominator. -/
theorem denseTail_eq_edges (V W : Finset ℕ) {t : ℝ} (ht : 0 ≤ t) :
    denseTail V W t = (thresholdEdges V W t).card/(V.card:ℝ)^2 := by
  rw [denseTail_eq_count V W ht,thresholdEdges_card]; push_cast; rfl

/-- Given any sufficiently cheap nonnegative envelope, the chosen threshold graph
has a nonempty maximizing rectangle on two copies of the separated vertex set. -/
theorem dense_maximal_rectangle {V P : Finset ℕ} (hn : 2 ≤ V.card) (hp : ∀ v ∈ V, 0 < v)
    (hP : ∀ p ∈ P, 0 < p) (hfail : volume.real (uncovered V (1/(2*V.card))) ≤ 1/(2:ℝ)^117)
    {f : ℝ → ℝ} (hnonneg : ∀ t > 0, 0 ≤ f t) (hf : IntervalIntegrable f volume 0 (607255/10^6))
    (hcost : (∫ t in (0:ℝ)..607255/10^6, f t) ≤ 146684/10^6) :
    let W := V \ hasClosePredecessor V (2^109)
    ∃ t ∈ Ioo (0:ℝ) (607255/10^6), ∃ L ⊆ W, ∃ R ⊆ W,
      let E := thresholdEdges V W t
      f t < E.card/(V.card:ℝ)^2 ∧ (rectangleEdges E L R).Nonempty ∧
      rectangleQuality P E W W ≤ rectangleQuality P E L R ∧
      ∀ U ⊆ L, ∀ T ⊆ R,
        ((rectangleEdges E U T).card^40 * (L.card*R.card)^28 ≤ (rectangleEdges E L R).card^40 * (U.card*T.card)^28) ∧
        ∀ p ∈ P, ¬(constantValuation L p ∧ constantValuation R p) → ∀ i j,
          (∀ x ∈ U, x.factorization p = i) → (∀ y ∈ T, y.factorization p = j) →
          (rectangleEdges E U T).card^40 * (p^Nat.dist i j)^11 * (L.card*R.card)^28 ≤
            (rectangleEdges E L R).card^40 * (U.card*T.card)^28 := by
  let W := V \ hasClosePredecessor V (2^109)
  obtain ⟨t,ht,hlt⟩ := dense_threshold_selection hn hp hfail hf hcost
  change f t < denseTail V W t at hlt
  rw [denseTail_eq_edges V W ht.1.le] at hlt
  let E := thresholdEdges V W t
  have hE : E.Nonempty := by
    by_contra! h; change f t < (E.card:ℝ)/(V.card:ℝ)^2 at hlt
    rw [h] at hlt; simp at hlt; exact (not_lt_of_ge (hnonneg t ht.1)) hlt
  have heq : rectangleEdges E W W = E := Finset.inter_eq_left.mpr (fun _ h => thresholdEdges_mem h)
  obtain ⟨L,hL,R,hR,he,hq,hmax⟩ := valuation_graph_selection W P hP E (by rw [heq]; exact hE)
  exact ⟨t,ht,L,hL,R,hR,hlt,he,hq,hmax⟩

end LonelyRunner
