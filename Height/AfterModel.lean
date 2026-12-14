module

public import Height.Assembly.Joined
public import Height.Round2Results
public import Height.Round3

@[expose] public section

/-! Status after tasks 5–8. The proof of RemovalGoal is still required. -/
set_option maxRecDepth 4096
namespace Height
open Schedule Checking

theorem majority_from_removal (remove : RemovalGoal J₀ K₀) : MajorityGoal N₀ :=
  majority_of_removal bounded_model remove

theorem height_from_removal (remove : RemovalGoal J₀ K₀) : HeightGoal coefficient N₀ :=
  height_of_removal bounded_model remove

theorem height_of_round3 (h9 : Task9) (h10 : Task10) (h11 : Task11) (h12 : Task12) :
    HeightGoal coefficient N₀ :=
  height_from_removal (h12 h9 h10 h11)

theorem integer_check_from_removal (remove : RemovalGoal J₀ K₀) (old : ClassicalReduction)
    (N : ℕ) : checkThrough coefficient N₀ N = true ↔ Through N :=
  integer_check bounded_model remove old N

end Height
