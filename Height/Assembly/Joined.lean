module

public import Height.Assembly.Charge
public import Height.Assembly.Comparison
public import Height.Assembly.Endpoints
public import Height.Assembly.Asymptotics
public import Height.Assembly.Removal
public import Height.Task3.Main
public import Height.Task4.Uyar

@[expose] public section

/-! Common 4.36 project, with all four original packages and both external
inputs. The outstanding propositions are exposed in the types. -/
set_option maxRecDepth 4096
namespace Height
open Schedule Checking

theorem recovery : RecoveryGoal := Work3.result.2
theorem rank : RankGoal := Work3.result.1

/-- Proposition 1.3, conditional on the model and the denominator argument. -/
theorem majority_of_removal (model : Model.ModelGoal) (remove : RemovalGoal J₀ K₀) :
    MajorityGoal N₀ :=
  majority_of_model standard (@Work4.uyar) model remove

/-- Both parts of Theorem 1.1 for the computable constants in the paper. -/
theorem height_of_removal (model : Model.ModelGoal) (remove : RemovalGoal J₀ K₀) :
    HeightGoal coefficient N₀ :=
  of_majority (growth J₀ K₀) (majority_of_removal model remove)

/-- The new large-count reduction needs only the results below the onset
and finite dyadic checks above it. -/
theorem large_counts (model : Model.ModelGoal) (remove : RemovalGoal J₀ K₀) {N : ℕ}
    (baseCases : ∀ j, 2 ≤ j → j ≤ N → j < N₀ → LR j)
    (tests : ∀ j, N₀ ≤ j → j ≤ N → test j (dyadic coefficient j) = true) : Through N := by
  have hh := height_of_removal model remove
  exact through hh baseCases (fun j hj le => (test_iff (hh.2.1.trans hj)).mp (tests j hj le))

/-- The exact minimum cutoff of Corollary 1.2 for integers, including the
external reduction at small counts. -/
theorem integer_check (model : Model.ModelGoal) (remove : RemovalGoal J₀ K₀)
    (old : ClassicalReduction) (N : ℕ) :
    checkThrough coefficient N₀ N = true ↔ Through N :=
  checkThrough_iff (height_of_removal model remove) old

end Height
