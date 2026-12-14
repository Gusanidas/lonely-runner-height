module

public import Height.Core
public import Height.Design
public import Height.Digits
public import Height.Rows

/-! Four independent targets, expressed as types, without proof constants.
Tasks 1 and 4 have separate named deliverables for the coefficient and
the external measure theorem. Final integration must apply the implication. -/
@[expose] public section
namespace Height

def Task1 (cg : ℚ → ℚ) : Prop := GrowthGoal cg
def Task2 : Prop := (DigitGoal → ComparisonGoal) ∧ MaskGoal ∧ SingleGoal
def Task3 : Prop := RankGoal ∧ RecoveryGoal
def Task4 : Prop := DigitGoal

end Height
