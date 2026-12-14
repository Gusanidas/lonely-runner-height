module

public import Height.Task5.Main
public import Height.Task6.Main
public import Height.Task7.Main
public import Height.Task8.Main

@[expose] public section

/-! Closed inputs for removing denominators. In particular, Proposition 5.1
has no dependency on a density estimate supplied by the caller. -/
namespace Height

theorem strips : StripGoal := @Work5.result
theorem density_estimate : Model.DensityGoal := @Work6.result
theorem bounded_model : Model.ModelGoal := Work7.result density_estimate
theorem translation_bound : Translation.ShiftGoal := Work8.result.1
theorem translation_mean : Translation.MeanGoal := Work8.result.2

end Height
