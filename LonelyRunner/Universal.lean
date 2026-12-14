module

public import LonelyRunner.GraphExclusion
public import LonelyRunner.SelectedGraph
public import LonelyRunner.ChosenCell

@[expose] public section

namespace LonelyRunner

set_option maxRecDepth 16384
open MeasureTheory

/-- Universal measure gain for every finite set of at least two distinct positive speeds. -/
theorem lonely_runner_uncovered_measure (V : Finset ℕ) (hn : 2 ≤ V.card) (hp : ∀ v ∈ V,0 < v) :
    (1:ℝ)/2^117 < volume.real (uncovered V (1/(2*V.card))) := by
  by_contra! hfail
  have hlarge : 2^116 ≤ V.card := by
    by_contra! h; exact hfail.not_gt (uncovered_measure_below_two_pow_116 hn hp h)
  let W := V \ hasClosePredecessor V (2^109)
  obtain ⟨t,ht,L,hL,R,hR,k,hf,he,hbudget,hquality⟩ := selected_reference_graph hn hp hfail
  obtain ⟨B,d,hB,hd,hgeo,hcert⟩ := chosen_cell_geometry (V := V) (W := W) (by omega)
    (fun v hv => hp v (Finset.mem_sdiff.mp hv).1) ht.1 ht.2.le hf
  exact exclude_selected_rectangle hlarge hp hL hR (thresholdEdges V W t) k hB hd ht.1 he hgeo hbudget hquality hcert

/-- The corresponding universal improvement in the common distance from the integers. -/
theorem lonely_runner_universal_gap (V : Finset ℕ) (hn : 2 ≤ V.card) (hp : ∀ v ∈ V,0 < v) :
    ∃ t : ℝ,∀ v ∈ V,(1+1/((2:ℝ)^117-1))/(2*V.card) < distZ (v*t) :=
  gap_of_uncovered_measure hn hp (by norm_num : (1:ℝ) < 2^117) (lonely_runner_uncovered_measure V hn hp)

end LonelyRunner
