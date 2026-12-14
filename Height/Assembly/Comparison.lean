module

public import Height.Task2.Main
public import Height.Task4.Main

/-! The discrete input is discharged here. Clients need no Boolean approximation
hypothesis when they compare rational rows. -/
public section
namespace Height

theorem comparison : ComparisonGoal := Work2.result.1 Work4.result
theorem masks : MaskGoal := Work2.result.2.1
theorem single : SingleGoal := Work2.result.2.2

end Height
