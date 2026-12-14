module

public import LonelyRunner.SlabSound
public import LonelyRunner.DeviationRange
public import LonelyRunner.SlabArithmetic

@[expose] public section

namespace LonelyRunner

theorem continuous_slab_budgets {j : ℕ} (hj : j<64) {t x y : ℝ} (hy : 0 ≤ y) (hyx : y < x) (ht : 0 < t)
    (htl : (607255/10^6)*(j:ℝ)/64 ≤ t) (hth : t ≤ (607255/10^6)*((j:ℝ)+1)/64)
    (hcor : t*(x^2-y^2) ≤ denseDeviation x-denseDeviation y) :
    t*(x+y) ≤ slabHeightBudget j ∧ t*(x^2-y^2) ≤ slabProductBudget j :=
  continuous_slab_budgets_of (@slab_grid_range) (@slab_cell_budget)
    dense_product_cap hj hy hyx ht htl hth hcor

end LonelyRunner
