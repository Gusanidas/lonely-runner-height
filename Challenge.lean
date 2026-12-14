module

public import Mathlib

/-!
# Subexponential height in the integer Lonely Runner problem

Alejandro Alvarez directed this work with AI assistance from Claude and Codex.
The formal statements and proofs have undergone agent review. Human review is pending.

Count a stationary observer among the N runners. A weak cover includes the equality
case. A strict failure is the negation of safety, so equality is not a failure.
Height always uses the gcd of the particular set under consideration.

The five statements at the end separate the induction hypothesis, the unconditional
majority and descent results, and the finite test above an explicit onset. The test
retains the smaller counts below onset as assumptions. The bound concerns each
speed. No comparable time bound for searching tuples is claimed.

The constants are intentionally explicit. Do not evaluate the tower-sized onset.
The Challenge imports only Mathlib. Its statement placeholders are independent
of the proofs checked in Solution.
-/

@[expose] public section
set_option autoImplicit false

namespace Height

noncomputable section
/-- A finite set of integer speeds. Positivity is imposed separately. -/
abbrev Speeds := Finset ℕ

/-- Every moving speed is positive. -/
def Positive (V : Speeds) : Prop := ∀ v ∈ V, 0 < v

/-- There are N − 1 distinct positive moving speeds. -/
def Valid (N : ℕ) (V : Speeds) : Prop := Positive V ∧ V.card + 1 = N

/-- The maximum speed, with value zero for the empty set. -/
def topSpeed (V : Speeds) : ℕ := V.sup id

/-- Greatest common divisor of the speeds. -/
def divisor (V : Speeds) : ℕ := V.gcd id

/-- Maximum after dividing through by the gcd. -/
def height (V : Speeds) : ℝ := (topSpeed V : ℝ) / divisor V

/-- The sublinear bound on logarithmic height, before the constant factor. -/
def phi (n : ℕ) : ℝ :=
  (n : ℝ) ^ (2/3 : ℝ) * (Real.log (2*(n:ℝ))) ^ (4/3 : ℝ)

/-- Some time on the unit circle puts all speeds at distance at least 1/N from zero. -/
def Safe (N : ℕ) (V : Speeds) : Prop :=
  ∃ t : UnitAddCircle, ∀ v ∈ V, 1/(N:ℝ) ≤ ‖v • t‖

/-- At every time some speed is at distance at most 1/N from zero. -/
def WeakCover (N : ℕ) (V : Speeds) : Prop :=
  ∀ t : UnitAddCircle, ∃ v ∈ V, ‖v • t‖ ≤ 1/(N:ℝ)

/-- The integer Lonely Runner assertion at the indicated total count. -/
def LR (N : ℕ) : Prop := ∀ V, Valid N V → Safe N V

end

/-! ## Explicit coefficient for the growth estimate -/
namespace Work1

/-- Integer separation ratio for the selection argument. -/
def ratioQ (δ : ℚ) : ℕ := ⌊4/δ⌋₊ + 1

/-- Number of selection levels. -/
def levelsQ (δ : ℚ) : ℕ := ⌈4800000/δ⌉₊

/-- Maximum size parameter in the selection argument. -/
def coeffQ (δ : ℚ) : ℕ := ratioQ δ ^ (levelsQ δ - 1)

/-- Bit allowance for one selection record. -/
def digitsQ (δ : ℚ) : ℕ := 2 + Nat.clog 2 ⌈66 * (coeffQ δ:ℚ) / δ⌉₊

/-- Cost bound for the three-speed tests. -/
def budgetQ (δ : ℚ) : ℚ :=
  ((digitsQ δ:ℚ)+1)*120000*coeffQ δ*(levelsQ δ:ℚ)^2 / δ + 4/δ

/-- Prime range multiplier for margin σ. -/
def T (σ : ℚ) := 8/σ

/-- Row count multiplier. -/
def M (σ : ℚ) := 1 + 2*T σ

/-- Auxiliary margin for the prime argument. -/
def eta (σ : ℚ) := σ/1000

/-- Per-row loss parameter. -/
def delta (σ : ℚ) := eta σ/2

/-- Coefficient for small primes. -/
def U (σ : ℚ) := 10000 / σ^2

/-- Rounded test budget coefficient. -/
def C₁ (σ : ℚ) : ℕ := ⌈1 + 8*M σ/eta σ + 2000*budgetQ (delta σ)⌉₊

/-- Threshold for the large-deficit growth estimate. -/
def onset (σ : ℚ) : ℕ := ⌈(1000*M σ/eta σ + (⌈12/delta σ⌉₊:ℕ) + T σ + 2)^6⌉₊

/-- Coefficient bounding logarithmic loss from the gcd. -/
def cg (σ : ℚ) : ℚ := 120*U σ + 2*C₁ σ + U σ*(onset σ:ℚ)^2/σ

end Work1

/-- Chosen surplus over half, measured as twice the excess proportion. -/
def margin : ℚ := 1 / 2^118

/-- Minimum count used by the growth argument. -/
def growthStart : ℕ := (1000 * 2^118)^2

/-- The positive rational constant C in the height theorem. -/
def coefficient : ℚ := 1 + 60 / margin + Work1.cg margin

/-! ## Explicit onset for the majority argument -/
namespace Schedule

/-- Maximum number of generators after J rounds. -/
def dimension (J : ℕ) := 720000 + J * (72*J)

/-- Power of the logarithm in the intermediate height budget. -/
def degree (J : ℕ) := 6 * 128 ^ (dimension J + J + 1)

/-- Binary logarithm of the onset for parameters J and K. -/
def startPower (J K : ℕ) :=
  max (max (10*K) (4*(dimension J+1))) (max (64*degree J^2) growthStart)

/-- Count from which the complexity budget fits below the square root. -/
def onset (J K : ℕ) := 2 ^ startPower J K

/-- Multiplier for an avoidance update. -/
def A : ℕ := 2^9000

/-- Reciprocal of the initial deficit tolerance. -/
def invU (a : ℕ) := max (10*2^119) (10^6*a^4)

/-- Reciprocal of the pair threshold. -/
def invXi (u : ℕ) := 8*u^2

/-- Reciprocal of the formal avoidance target. -/
def invRho (u : ℕ) := 100 * invXi u * 2^(12*invXi u)

/-- Number of model rounds allowed. -/
def rounds (u : ℕ) := 200000000 * invRho u

/-- Initial complexity parameter. -/
def base (a u : ℕ) :=
  max (max (max (2^32) (10^6*a)) (max (2^119) (invRho u)))
    (max (12*rounds u) (dimension (rounds u)+3))

/-- Chosen round bound. -/
def J₀ := rounds (invU A)

/-- Chosen initial complexity. -/
def K₀ := base A (invU A)

/-- First count covered by the effective large-count height estimate. -/
def N₀ := onset J₀ K₀

end Schedule

/-! ## Individual speed cutoff and finite arithmetic test -/
namespace Checking

/-- Least integer with cube at least a. -/
def cubeUp (a : ℕ) : ℕ := if a = 0 then 0 else Nat.nthRoot 3 (a-1) + 1

/-- Rounded binary logarithm of the speed cutoff. -/
def exponent (C : ℚ) (j : ℕ) : ℕ :=
  2 * ⌈C⌉₊ * cubeUp (j^2) * cubeUp (Nat.clog 2 (2*j) ^ 4)

/-- Maximum primitive speed to check at count j. -/
def dyadic (C : ℚ) (j : ℕ) : ℕ := 2 ^ exponent C j

/-- The integer conjecture at every count from two through N inclusive. -/
def Through (N : ℕ) : Prop := ∀ j, 2 ≤ j → j ≤ N → LR j

/-- Speed u is safe at the candidate endpoint (jk + 1)/(jv), by modular arithmetic. -/
def pass (j v k u : ℕ) : Prop :=
  let r := u * (j*k+1) % (j*v)
  v ≤ min r (j*v-r)

end Checking
end Height

namespace LonelyRunnerHeight

open Height Height.Schedule Height.Checking Filter Asymptotics

/-- Enumerate primitive subsets of the indicated interval. For each subset,
test the left endpoints of the allowed intervals, including isolated safe times. -/
def finiteTest (j B : ℕ) : Prop :=
  ∀ V ∈ Finset.powersetCard (j-1) (Finset.Icc 1 B), divisor V = 1 →
    ∃ v ∈ V, ∃ k ∈ Finset.range v, ∀ u ∈ V, pass j v k u

/-- With all smaller cases assumed, even a weak cover has bounded height.
The constants are explicit and common to all counts. -/
theorem weak_cover_bound :
    0 < coefficient ∧ 2 ≤ N₀ ∧
    ∀ (N : ℕ) (V : Speeds), N₀ ≤ N → Valid N V →
      (∀ j, 2 ≤ j → j < N → LR j) → WeakCover N V →
      Real.log (height V) ≤ (coefficient : ℝ) * phi N := by
  sorry

/-- Without smaller cases, some strict majority has low height after its own normalization. -/
theorem majority (N : ℕ) (V : Speeds) (h : N₀ ≤ N) (hv : Valid N V) (hc : WeakCover N V) :
    ∃ S : Speeds, S ⊆ V ∧ (1/2 + 1/2^119 : ℝ) * N < S.card ∧
      Real.log (height S) ≤ Real.sqrt N := by
  sorry

/-- Without smaller cases, a strict failure yields another failure with the stated
height bound. It keeps more than N/2 of the original speeds and can add new ones. -/
theorem descent (N : ℕ) (V : Speeds) (h : 2*N₀ ≤ N) (hv : Valid N V) (hf : ¬ Safe N V) :
    ∃ (M : ℕ) (U : Speeds), N < 2*M ∧ M ≤ N ∧ Valid M U ∧ ¬ Safe M U ∧
      N < 2*(V ∩ U).card ∧ Real.log (height U) ≤ ((coefficient : ℝ)+1) * phi M := by
  sorry

/-- Above the onset, the indicated finite tests suffice in place of the corresponding
integer cases. The cases below onset through the target remain on the right. -/
theorem finite_check (N : ℕ) :
    Through N ↔
      (∀ j, 2 ≤ j → j ≤ N → j < N₀ → LR j) ∧
      (∀ j, N₀ ≤ j → j ≤ N → finiteTest j (dyadic coefficient j)) := by
  sorry

/-- Logarithmic size of the same cutoff. In particular its ratio to j tends to zero. -/
theorem subexponential_cutoff :
    (∀ j : ℕ, 2 ≤ j → Real.log (dyadic coefficient j : ℝ) ≤
      72 * (⌈coefficient⌉₊ : ℝ) * phi j) ∧
    (fun j : ℕ => Real.log (dyadic coefficient j : ℝ)) =o[atTop] (fun j : ℕ => (j : ℝ)) := by
  sorry

end LonelyRunnerHeight
