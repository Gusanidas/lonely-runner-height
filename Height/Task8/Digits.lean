module

public import Height.Task8.Coupling
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Data.Nat.ModEq

@[expose] public section
namespace Height.Work8

/-- Digits are represented by their residue and the quotient above that residue. -/
def splitDigits (hi lo : ℕ) : Fin (hi * lo) ≃ Fin lo × Fin hi :=
  finProdFinEquiv.symm.trans (Equiv.prodComm _ _)

lemma splitDigits_low {hi lo : ℕ} (x : Fin (hi * lo)) :
    ((splitDigits hi lo x).1 : ℕ) = (x : ℕ) % lo := rfl

lemma overwrite_value {hi lo : ℕ} (a : Fin lo) (x : Fin (hi * lo)) :
    ((splitDigits hi lo).symm (a, (splitDigits hi lo x).2) : ℕ) =
      (a : ℕ) + lo * ((x : ℕ) / lo) := rfl

lemma overwrite_low {hi lo : ℕ} (a : Fin lo) (x : Fin (hi * lo)) :
    ((splitDigits hi lo).symm (a, (splitDigits hi lo x).2) : ℕ) ≡ a [MOD lo] := by
  rw [Nat.ModEq, overwrite_value, Nat.add_mul_mod_self_left]

/-- For nested prime-power moduli, agreement on the common digits suffices to
    preserve any previously satisfied congruence. -/
lemma overwrite_preserves {hi lo q : ℕ} (a : Fin lo) (x : Fin (hi * lo))
    (hq : q ∣ lo ∨ lo ∣ q) (h : (a : ℕ) ≡ x [MOD q.gcd lo]) :
    ((splitDigits hi lo).symm (a, (splitDigits hi lo x).2) : ℕ) ≡ x [MOD q] := by
  rcases hq with hq | hq
  · rw [Nat.gcd_eq_left hq] at h
    exact ((overwrite_low a x).of_dvd hq).trans h
  · rw [Nat.gcd_eq_right hq, Nat.ModEq, Nat.mod_eq_of_lt a.isLt] at h
    have he : a = (splitDigits hi lo x).1 := Fin.ext h
    rw [he]
    change ((splitDigits hi lo).symm (splitDigits hi lo x) : ℕ) ≡ x [MOD q]
    rw [Equiv.symm_apply_apply]

end Height.Work8
