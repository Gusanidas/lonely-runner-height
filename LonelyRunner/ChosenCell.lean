module

public import LonelyRunner.CellGeometry
public import LonelyRunner.SlabBudgets

@[expose] public section

namespace LonelyRunner

set_option maxRecDepth 16384

theorem chosen_cell_geometry {V W : Finset ℕ} (hn : 0 < V.card) (hp : ∀ u ∈ W,0 < u)
    {t : ℝ} (ht : 0 < t) (hC : t ≤ 607255/10^6) (hf : certifiedEnvelope t < 1) :
    ∃ B d : ℝ,0 < B ∧ 0 < d ∧
      (∀ z ∈ thresholdEdges V W t, ((z.1/z.1.gcd z.2:ℕ):ℝ) ≤ B*V.card/t ∧
        ((z.2/z.2.gcd z.1:ℕ):ℝ) ≤ B*V.card/t ∧
        ((z.1/z.1.gcd z.2:ℕ):ℝ)*((z.2/z.2.gcd z.1:ℕ):ℝ) ≤ d*(V.card:ℝ)^2/t) ∧
      d^11*(denseCoefficient (B^2/(d*t)))^22 ≤ (certifiedEnvelope t)^40*t^11*(951664/10^6)^22 :=
  chosen_cell_geometry_of (@continuous_slab_budgets) hn hp ht hC hf

end LonelyRunner
