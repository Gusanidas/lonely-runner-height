module

public import Height.AfterModel
public import Height.Task9.Main
public import Height.Task10.Main
public import Height.Task11.Main
public import Height.Task12.Main

@[expose] public section

/-! Composition of all twelve tasks. Build this module from integration/Task4,
which contains the Uyar proof. The last theorem alone uses ClassicalReduction. -/
set_option autoImplicit false
set_option maxRecDepth 4096

namespace Height
open Schedule Checking

/-- Denominator removal and its numerical update bounds in §6. -/
theorem removal : RemovalGoal J₀ K₀ :=
  Work12.result Work9.result Work10.result Work11.result

/-- Proposition 1.3 does not use the conjecture at smaller runner counts. -/
theorem majority : MajorityGoal N₀ :=
  majority_from_removal removal

/-- Theorem 1.1, both the weak-cover bound under induction and the
descent assertion for strict failures without induction. -/
theorem height_and_descent : HeightGoal coefficient N₀ :=
  height_from_removal removal

/-- The dyadic test is exact above the onset when all lower counts through
the target below the onset are supplied. This also covers targets below N₀. -/
theorem large_checks_iff (N : ℕ) :
    Through N ↔
      (∀ j, 2 ≤ j → j ≤ N → j < N₀ → LR j) ∧
      (∀ j, N₀ ≤ j → j ≤ N → test j (dyadic coefficient j) = true) := by
  constructor
  · intro all
    refine ⟨fun j hj hN _ => all j hj hN, ?_⟩
    intro j hj hN
    have two : 2 ≤ j := height_and_descent.2.1.trans hj
    exact (test_iff two).mpr (fun V hv _ _ => all j two hN V hv)
  · exact fun h => large_counts bounded_model removal h.1 h.2

/-- Corollary 1.2 for integers with the exact minimum cutoff, conditional
on the classical bounded-counterexample implication. -/
theorem integer_check_of_classical (old : ClassicalReduction) (N : ℕ) :
    checkThrough coefficient N₀ N = true ↔ Through N :=
  integer_check_from_removal removal old N

end Height
