module

public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
The injectivity and nonzero-test steps in §§3–4 of three_speed.md.
The inputs are the distinct absolute determinants and their common
interval. The complete selection theorem is in ThreeSpeedTheorem.lean.
-/

namespace LonelyRunner.FirstFailure.ThreeSpeed

/-- Separation of scaled determinant intervals. For a geometric list of
multipliers, q is the common ratio, and D and E bound all determinants. -/
lemma scaled_lt {b c q D E x y : ℤ}
    (hb : 0 < b) (hc : 0 < c) (hD : 0 < D) (hE : E < q * D)
    (hx : x ≤ E) (hy : D ≤ y) (hgap : b * q ≤ c) :
    b * x < c * y := by
  calc
    b * x < b * (q * D) := mul_lt_mul_of_pos_left (lt_of_le_of_lt hx hE) hb
    _ = b * q * D := by ring
    _ ≤ c * D := mul_le_mul_of_nonneg_right hgap hD.le
    _ ≤ c * y := mul_le_mul_of_nonneg_left hy hc.le

/-- Injectivity of the vector list a P + b P_j for a fixed pivot P=(u,m). -/
theorem combination_injective {ι : Type*} {u m q D E : ℤ} {v n : ι → ℤ}
    (hu : u ≠ 0) (hD : 0 < D) (hE : E < q * D)
    (bounds : ∀ i, D ≤ |u * n i - m * v i| ∧ |u * n i - m * v i| ≤ E)
    (distinct : Function.Injective (fun i => |u * n i - m * v i|))
    {a b a' b' : ℤ} {j k : ι}
    (hb : 0 < b) (hb' : 0 < b')
    (gap : b = b' ∨ b * q ≤ b' ∨ b' * q ≤ b)
    (first : a * u + b * v j = a' * u + b' * v k)
    (second : a * m + b * n j = a' * m + b' * n k) :
    a = a' ∧ b = b' ∧ j = k := by
  have hd : b * (u * n j - m * v j) = b' * (u * n k - m * v k) := by
    linear_combination u * second - m * first
  have he := congrArg (fun z : ℤ => |z|) hd
  rw [abs_mul b, abs_mul b', abs_of_pos hb, abs_of_pos hb'] at he
  have hbb : b = b' := by
    rcases gap with h | h | h
    · exact h
    · exact False.elim ((scaled_lt hb hb' hD hE (bounds j).2 (bounds k).1 h).ne he)
    · exact False.elim ((scaled_lt hb' hb hD hE (bounds k).2 (bounds j).1 h).ne he.symm)
  subst b'
  have hjk := distinct (show |u * n j - m * v j| = |u * n k - m * v k| from
    mul_left_cancel₀ hb.ne' he)
  subst k
  exact ⟨mul_right_cancel₀ hu (add_right_cancel first), rfl, rfl⟩

/-- A collision of two distinct vectors at radius less than one gives a
nonzero test frequency. The same frequency works at every time with
sufficiently close signed errors, even if the nearest integers change. -/
theorem collision_test {u v m n m' n' : ℤ} {t t' ε : ℝ}
    (hε : 0 < ε) (h1 : ε ≤ 1)
    (different : ¬ (u = v ∧ m = n))
    (close : |(u * t - m) - (v * t - n)| < ε / 4)
    (net : |((u * t' - m') - (v * t' - n')) -
        ((u * t - m) - (v * t - n))| ≤ 3 * ε / 32) :
    u - v ≠ 0 ∧ |((u - v : ℤ) : ℝ) * t' - ((m' - n' : ℤ) : ℝ)| < ε := by
  constructor
  · intro hz
    have huv := sub_eq_zero.mp hz
    subst v
    have hmn : |((n - m : ℤ) : ℝ)| < 1 := by
      push_cast
      rw [show (n : ℝ) - m = (u * t - m) - (u * t - n) by ring]
      linarith
    have : |n - m| < (1 : ℤ) := by exact_mod_cast hmn
    rw [abs_lt] at this
    exact different ⟨rfl, by omega⟩
  · push_cast
    rw [show ((u : ℝ) - v) * t' - ((m' : ℝ) - n') =
      ((u * t' - m') - (v * t' - n')) by ring]
    rw [abs_lt] at close ⊢
    rw [abs_le] at net
    constructor <;> linarith

#print axioms combination_injective
#print axioms collision_test

end LonelyRunner.FirstFailure.ThreeSpeed
