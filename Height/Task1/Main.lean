module

public import Height.Contracts
public import Height.Task1.PrimePower
public import Height.Task1.Maximum

@[expose] public section

/-! Growth from a fixed majority, Proposition 1.4. The rational coefficient
is defined in Coefficient.lean, with exact cast and ceiling lemmas. -/
namespace Height.Work1

theorem result : Height.Task1 Height.Work1.cg := by
  intro σ hσ hσ'
  exact ⟨cg_pos hσ, max_goal (by exact_mod_cast hσ) (by exact_mod_cast hσ'),
    gcd_goal hσ hσ'⟩

end Height.Work1
