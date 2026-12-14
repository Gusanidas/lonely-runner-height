module

public import LonelyRunner.GoodEdges
public import LonelyRunner.QualityBudget
public import LonelyRunner.EnvelopeIntegral
public import LonelyRunner.PrimePartition
public import LonelyRunner.DenseGraph

@[expose] public section

namespace LonelyRunner

set_option maxRecDepth 16384
set_option maxHeartbeats 1500000
open MeasureTheory Finset Set

/-- Under failure there is an actual large-prime reference system at a threshold beating
the certified integral envelope. Its remaining graph obeys both the mass and the quality bounds. -/
theorem selected_reference_graph {V : Finset ℕ} (hn : 2 ≤ V.card) (hp : ∀ u ∈ V,0 < u)
    (hfail : volume.real (uncovered V (1/(2*V.card))) ≤ 1/(2:ℝ)^117) :
    let W := V \ hasClosePredecessor V (2^109)
    ∃ t ∈ Ioo (0:ℝ) (607255/10^6), ∃ L ⊆ W,∃ R ⊆ W,∃ k : ℕ → ℕ,
      let E := thresholdEdges V W t
      let G := rectangleEdges E L R
      let A := activeSpeedPrimes V L R
      let size : ℝ := (L.card:ℝ)*R.card
      let ρ := G.card/size
      certifiedEnvelope t < 1 ∧ G.Nonempty ∧
        ((G \ goodEdges A k G).card:ℝ)/size ≤ discardedEnvelope ρ ∧
        (certifiedEnvelope t)^40*(V.card:ℝ)^24 < ρ^40*size^12*(valuationGain (largeSpeedPrimes V) L R:ℝ)^11 := by
  let W := V \ hasClosePredecessor V (2^109)
  let P := largeSpeedPrimes V
  have H := dense_maximal_rectangle (P := P) hn hp (fun p h => (largeSpeedPrimes_mem h).1.pos) hfail
    (fun t _ => certifiedEnvelope_nonneg t) certifiedEnvelope_integrable (certifiedEnvelope_integral.le.trans (by norm_num))
  obtain ⟨t,ht,L,hL,R,hR,hbig,he,hq,hmax⟩ := H
  let E := thresholdEdges V W t
  let G := rectangleEdges E L R
  let A := activeSpeedPrimes V L R
  have hfree U hU T hT := (hmax U hU T hT).1
  have hh (p : ℕ) (hm : p ∈ A) := activeSpeedPrimes_mem hm
  obtain ⟨k,hk⟩ := good_edges_budget A E L R (fun p hm => ⟨(hh p hm).1,(hh p hm).2.1⟩) he hfree
    (fun p hm U hU T hT => (hmax U hU T hT).2 p (Finset.mem_sdiff.mp hm).1 (hh p hm).2.2)
  have hE : E ⊆ W ×ˢ W := by
    intro z hz
    rcases Finset.mem_union.mp hz with h|h
    · exact (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).1
    · obtain ⟨q,hq,rfl⟩ := Finset.mem_map.mp h
      obtain ⟨hu,hv⟩ := Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      exact Finset.mem_product.mpr ⟨hv,hu⟩
  have hW : W.card ≤ V.card := Finset.card_le_card Finset.sdiff_subset
  have hEc : E.card ≤ V.card*V.card := (Finset.card_le_card hE).trans ((Finset.card_product W W).le.trans (Nat.mul_le_mul hW hW))
  have hn' : 0 < (V.card:ℝ) := by exact_mod_cast (by omega : 0 < V.card)
  have hρ : (E.card:ℝ)/(V.card:ℝ)^2 ≤ 1 := (div_le_one (sq_pos_of_pos hn')).mpr (by simpa only [sq,Nat.cast_mul] using (Nat.cast_le (α := ℝ)).mpr hEc)
  exact ⟨t,ht,L,hL,R,hR,k,hbig.trans_le hρ,he,hk,graph_quality_mass hW hE he (certifiedEnvelope_nonneg t) hbig hq⟩

end LonelyRunner
