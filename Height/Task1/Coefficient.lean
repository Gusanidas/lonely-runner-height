module

public import Height.Task1.Rows
public import Mathlib.Data.Rat.Floor

@[expose] public section

/-! Computable versions of the constants in (cg). No evaluation of the
large powers is required. -/
namespace Height.Work1
open LonelyRunner.FirstFailure.ThreeSpeed

def ratioQ (δ : ℚ) : ℕ := ⌊4/δ⌋₊ + 1
def levelsQ (δ : ℚ) : ℕ := ⌈4800000/δ⌉₊
def coeffQ (δ : ℚ) : ℕ := ratioQ δ ^ (levelsQ δ - 1)
def digitsQ (δ : ℚ) : ℕ := 2 + Nat.clog 2 ⌈66 * (coeffQ δ:ℚ) / δ⌉₊
def budgetQ (δ : ℚ) : ℚ :=
  ((digitsQ δ:ℚ)+1)*120000*coeffQ δ*(levelsQ δ:ℚ)^2 / δ + 4/δ

def T (σ : ℚ) := 8/σ
def M (σ : ℚ) := 1 + 2*T σ
def eta (σ : ℚ) := σ/1000
def delta (σ : ℚ) := eta σ/2
def U (σ : ℚ) := 10000 / σ^2
def C₁ (σ : ℚ) : ℕ := ⌈1 + 8*M σ/eta σ + 2000*budgetQ (delta σ)⌉₊
def onset (σ : ℚ) : ℕ := ⌈(1000*M σ/eta σ + (⌈12/delta σ⌉₊:ℕ) + T σ + 2)^6⌉₊
def cg (σ : ℚ) : ℚ := 120*U σ + 2*C₁ σ + U σ*(onset σ:ℚ)^2/σ

private lemma floorQ (x : ℚ) : ⌊(x:ℝ)⌋₊ = ⌊x⌋₊ := by
  rw [← Int.floor_toNat, Rat.floor_cast, Int.floor_toNat]

private lemma ceilQ (x : ℚ) : ⌈(x:ℝ)⌉₊ = ⌈x⌉₊ := by
  rw [← Int.ceil_toNat, Rat.ceil_cast, Int.ceil_toNat]

theorem digitsQ_le (δ : ℚ) (k : ℕ) :
    digitsQ δ ≤ 2+k ↔ 66 * (coeffQ δ : ℚ) / δ ≤ ((2^k : ℕ):ℚ) := by
  rw [digitsQ, Nat.add_le_add_iff_left, Nat.clog_le_iff_le_pow (by decide : 1 < 2),
    Nat.ceil_le]

theorem budgetQ_eq (δ : ℚ) : (budgetQ δ : ℝ) = budgetConstant (δ:ℝ) := by
  have r : ratioQ δ = ratioBase (δ:ℝ) := by
    rw [ratioQ,ratioBase,← floorQ]
    push_cast
    rfl
  have j : levelsQ δ = levels (δ:ℝ) := by
    rw [levelsQ,levels,← ceilQ]
    push_cast
    rfl
  have a : coeffQ δ = coeff (δ:ℝ) := by rw [coeffQ,coeff,r,j]
  have d : digitsQ δ = digits (δ:ℝ) := by
    rw [digitsQ,digits,← ceilQ]
    push_cast
    rw [a]
  unfold budgetQ budgetConstant
  push_cast
  rw [d,a,j]

theorem C₁_spec (σ : ℚ) :
    C₁ σ = ⌈1 + 8*(1 + 2*(8/(σ:ℝ)))/(σ/1000) +
      2000*budgetConstant ((σ:ℝ)/1000/2)⌉₊ := by
  rw [C₁, ← ceilQ]
  push_cast
  rw [budgetQ_eq]
  unfold delta eta M T
  push_cast
  rfl

theorem onset_spec (σ : ℚ) :
    onset σ = ⌈(1000*(1 + 2*(8/(σ:ℝ)))/(σ/1000) +
      (⌈12/((σ:ℝ)/1000/2)⌉₊:ℕ) + 8/(σ:ℝ) + 2)^6⌉₊ := by
  rw [onset, ← ceilQ, ← ceilQ (12/delta σ)]
  unfold delta eta M T
  push_cast
  rfl

theorem cg_cast (σ : ℚ) :
    (cg σ:ℝ) = 120*(10000/(σ:ℝ)^2) + 2*(C₁ σ:ℝ) +
      (10000/(σ:ℝ)^2)*(onset σ:ℝ)^2/σ := by
  unfold cg U
  push_cast
  rfl

theorem cg_pos {σ : ℚ} (hσ : 0 < σ) : 0 < cg σ := by
  unfold cg U
  positivity

end Height.Work1
