module

public import Height.Design
import Mathlib.Tactic.Linarith

/-! All height bookkeeping is symbolic. -/
public section
namespace Height.Work3

private theorem totalCost {s t k a : ℕ} (hk : k ≤ s) (hs : s ≤ a) (ha : 1 ≤ a)
    (ht : 4 ≤ t) (hat : a+1 ≤ t) :
    (s+1) * (3*t)^a * (k.factorial * (4*t*((3*t)^a)^3)^k) ≤ t^(12*a^2) := by
  have ht0 : 0 < t := by omega
  have hp : (3*t)^a ≤ t^(2*a) := by
    rw [pow_mul, sq]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (by omega)) _
  have hr : 4*t*((3*t)^a)^3 ≤ t^(2 + 2*a*3) := by
    rw [pow_add, pow_mul t (2*a), sq]
    exact Nat.mul_le_mul (Nat.mul_le_mul_right _ ht) (Nat.pow_le_pow_left hp 3)
  have hf : k.factorial ≤ t^a :=
    (Nat.factorial_le_pow k).trans ((Nat.pow_le_pow_left (show k ≤ t by omega) k).trans
      (Nat.pow_le_pow_right ht0 (hk.trans hs)))
  have hR : (4*t*((3*t)^a)^3)^k ≤ (t^(2 + 2*a*3))^a :=
    (Nat.pow_le_pow_left hr k).trans (Nat.pow_le_pow_right (Nat.pow_pos ht0) (hk.trans hs))
  calc
    _ ≤ t^1 * t^(2*a) * (t^a * (t^(2 + 2*a*3))^a) :=
      Nat.mul_le_mul (Nat.mul_le_mul (by rw [pow_one]; omega) hp) (Nat.mul_le_mul hf hR)
    _ ≤ _ := by
      rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      apply Nat.pow_le_pow_right ht0
      nlinarith [Nat.mul_le_mul_right a ha]

theorem heightCap {x s k : ℕ} (hx : 128 ≤ x) (hk : k ≤ s) (hs : s ≤ x^5) :
    let T := 2^(x^114)
    let A := (3*T)^(x^5)
    (s+1)*A*(k.factorial * (4*T*A^3)^k) ≤ 2^(x^128) := by
  have hx0 : 0 < x := by omega
  have ha : x ≤ x^5 := Nat.le_self_pow (by decide) _
  have hat : x^5 + 1 ≤ 2^(x^114) :=
    Nat.succ_le_of_lt ((Nat.pow_le_pow_right hx0 (by decide : 5 ≤ 114)).trans_lt
      Nat.lt_two_pow_self)
  have ht : 4 ≤ 2^(x^114) := le_trans (show 4 ≤ x^5 + 1 by omega) hat
  refine (totalCost hk hs (Nat.pow_pos hx0) ht hat).trans ?_
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  calc
    x^114 * (12 * (x^5)^2) = x^124 * 12 := by ring
    _ ≤ x^124 * x^4 := Nat.mul_le_mul_left _ ((show 12 ≤ x by omega).trans
      (Nat.le_self_pow (by decide) _))
    _ = x^128 := by rw [← pow_add]

end Height.Work3
