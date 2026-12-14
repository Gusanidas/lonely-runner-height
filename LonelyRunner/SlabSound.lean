module

public import LonelyRunner.SlabChecks
public import LonelyRunner.SlabLogic

@[expose] public section

namespace LonelyRunner

theorem slab_grid_range {i : ℕ} (hi : i<2016) {t : ℝ} (ht : (i:ℝ)/96 ≤ t) (ht' : t ≤ ((i:ℝ)+1)/96) :
    (slabLower i:ℝ)/2^28 ≤ denseDeviation t ∧ denseDeviation t ≤ (slabUpper i:ℝ)/2^28 :=
  slab_range_of_grid (slabSplitIndex hi).1 ht ht'

theorem slab_cell_budget {i k j : ℕ} (hi : i<2016) (hk : k ≤ i) (hh : i+k ≤ 2016) (ha : i*(i-(k+1)) ≤ 56000)
    (hj : 6 ≤ j) (hj' : j<64) (hheight : j*(607255*(i+k)) ≤ 1194600*96*64) (hgap : 0 ≤ slabUpper i-slabLower k)
    (harea : j*(2^28*607255*(i^2-(k+1)^2)) ≤ (slabUpper i-slabLower k).toNat*96^2*64*10^6) :
    i+k+2 ≤ slabHeight j ∧ (i+1)^2-k^2 ≤ slabArea j :=
  slab_budget_of_cell ((slabSplitIndex hi).2 k hk hh ha) hj hj' hheight hgap harea

end LonelyRunner
