module

public import Mathlib.Data.Rat.Floor
public import Mathlib.Algebra.BigOperators.Group.List.Basic

@[expose] public section

namespace LonelyRunner

/-- Integer numerators for a weight and its two radii. Each column has a denominator
shared by the entire law. -/
structure RadiusRow where
  wt : ℕ
  lower : ℕ
  upper : ℕ
  deriving DecidableEq, Repr, Inhabited

structure RadiusTable where
  weightDen : ℕ
  lowerDen : ℕ
  upperDen : ℕ
  rows : List RadiusRow

namespace RadiusTable

def weight (D : RadiusTable) (r : RadiusRow) : ℚ := (r.wt : ℚ) / D.weightDen
def base (D : RadiusTable) (r : RadiusRow) : ℚ := (r.lower : ℚ) / D.lowerDen
def top (D : RadiusTable) (r : RadiusRow) : ℚ := (r.upper : ℚ) / D.upperDen

def mean (D : RadiusTable) : ℚ :=
  (D.rows.map fun r => D.weight r * (D.base r * (D.top r-D.base r))).sum

def gain (D : RadiusTable) : ℚ := (D.rows.map fun r => D.weight r * (1-D.base r/D.top r)).sum

def floorSum (D : RadiusTable) (n d : ℕ) : ℕ :=
  (D.rows.map fun r => r.wt*r.lower *
    ((r.upper*n / (D.upperDen*d)) - (r.lower*n / (D.lowerDen*d)))).sum

/-- Check the slope bound at `n/d` by an integer cross multiplication. -/
def checkAt (D : RadiusTable) (p q n d : ℕ) : Bool :=
  decide (D.floorSum n d * d * q ≤ D.weightDen * D.lowerDen * p * n)

def checkRow (D : RadiusTable) (p q l h Z upper : ℕ) : Bool :=
  (List.range (upper * Z / D.upperDen + 1)).all fun k =>
    decide (k*D.upperDen*h < l*upper) || D.checkAt p q (k*D.upperDen) upper

/-- Check all upper-radius knots in `[l/h, Z]`, and the left endpoint itself. -/
def checkBand (D : RadiusTable) (p q l h Z : ℕ) : Bool :=
  D.checkAt p q l h && D.rows.all fun r => D.checkRow p q l h Z r.upper

end RadiusTable
end LonelyRunner
