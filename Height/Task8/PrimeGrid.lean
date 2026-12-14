module

public import Height.Task8.Grid
public import Height.Task8.Digits
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section
namespace Height.Work8

open Finset
open scoped Classical
noncomputable section

abbrev PrimeIndex (M : ℕ) := ↥M.primeFactors

def primePower {M : ℕ} (q : ℕ) (p : PrimeIndex M) : ℕ :=
  p.val ^ q.factorization p.val

lemma primePower_pos {M : ℕ} (q : ℕ) (p : PrimeIndex M) : 0 < primePower q p :=
  pow_pos (Nat.mem_primeFactors.mp p.property).1.pos _

lemma primePower_dvd {M q : ℕ} (hq : q ≠ 0) (p : PrimeIndex M) :
    primePower q p ∣ q :=
  ((Nat.mem_primeFactors.mp p.property).1.pow_dvd_iff_le_factorization hq).mpr le_rfl

lemma primePower_prod {M q : ℕ} (hM : M ≠ 0) (hq : q ≠ 0) (hd : q ∣ M) :
    ∏ p : PrimeIndex M, primePower q p = q := by
  simp only [primePower]
  rw [← Finset.prod_subtype M.primeFactors (fun _ => Iff.rfl)
    (fun p => p ^ q.factorization p)]
  calc
    _ = ∏ p ∈ q.primeFactors, p ^ q.factorization p := by
      symm
      refine prod_subset ?_ ?_
      · intro p hp
        obtain ⟨hprime, hpd, _⟩ := Nat.mem_primeFactors.mp hp
        exact Nat.mem_primeFactors.mpr ⟨hprime, hpd.trans hd, hM⟩
      · intro p hpM hp
        rw [Nat.factorization_eq_zero_of_not_dvd (fun hd =>
          hp (Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp hpM).1, hd, hq⟩)), pow_zero]
    _ = q := Nat.prod_factorization_pow_eq_self hq

lemma modEq_of_primePowers {M q a b : ℕ} (hq : q ≠ 0) (hM : M ≠ 0) (hd : q ∣ M)
    (h : ∀ p : PrimeIndex M, a ≡ b [MOD primePower q p]) :
    a ≡ b [MOD q] := by
  wlog hab : a ≤ b generalizing a b
  · exact (this (fun p => (h p).symm) (le_of_not_ge hab)).symm
  rw [Nat.modEq_iff_dvd' hab]
  by_cases hz : b - a = 0
  · simp [hz]
  rw [← Nat.factorization_prime_le_iff_dvd hq hz]
  intro p hp
  by_cases hpd : p ∣ q
  · have hpM : p ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd.trans hd, hM⟩
    exact (hp.pow_dvd_iff_le_factorization hz).mp
      ((Nat.modEq_iff_dvd' hab).mp (h ⟨p, hpM⟩))
  · rw [Nat.factorization_eq_zero_of_not_dvd hpd]
    exact Nat.zero_le _

/-- The full prime-power decomposition, with trivial factors when a prime
    of the common period does not divide the chosen row denominator. -/
def primeDigits {M q : ℕ} [NeZero q] (hM : M ≠ 0) (hd : q ∣ M) :
    ZMod q ≃ (∀ p : PrimeIndex M, Fin (primePower q p)) := by
  let f (z : ZMod q) (p : PrimeIndex M) : Fin (primePower q p) :=
    ⟨z.val % primePower q p, Nat.mod_lt _ (primePower_pos q p)⟩
  refine Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨?_, ?_⟩)
  · intro x y h
    apply ZMod.val_injective q
    exact Nat.ModEq.eq_of_lt_of_lt
      (modEq_of_primePowers (NeZero.ne q) hM hd (fun p => by
        have hp : f x p = f y p := congrFun h p
        exact congrArg Fin.val hp)) x.val_lt y.val_lt
  · rw [ZMod.card, Fintype.card_pi]
    simp only [Fintype.card_fin, primePower_prod hM (NeZero.ne q) hd]

lemma primeDigits_apply {M q : ℕ} [NeZero q] (hM : M ≠ 0) (hd : q ∣ M)
    (z : ZMod q) (p : PrimeIndex M) :
    ((primeDigits hM hd z p).val) = z.val % primePower q p := rfl

def upperPower {M : ℕ} (q : ℕ) (p : PrimeIndex M) : ℕ :=
  p.val ^ (M.factorization p.val - q.factorization p.val)

lemma primePower_mul {M q : ℕ} [NeZero M] [NeZero q] (hd : q ∣ M) (p : PrimeIndex M) :
    upperPower q p * primePower q p = primePower M p := by
  have hl := (Nat.factorization_le_iff_dvd (NeZero.ne q) (NeZero.ne M)).mpr hd p.val
  simp only [upperPower, primePower, ← pow_add, Nat.sub_add_cancel hl]

def localSplit {M q : ℕ} [NeZero M] [NeZero q] (hd : q ∣ M) (p : PrimeIndex M) :
    Fin (primePower M p) ≃ Fin (primePower q p) × Fin (upperPower q p) :=
  (finCongr (primePower_mul hd p).symm).trans (splitDigits _ _)

def transposeProd {ι : Type*} (A B : ι → Type*) :
    (∀ i, A i × B i) ≃ (∀ i, A i) × (∀ i, B i) where
  toFun x := (fun i => (x i).1, fun i => (x i).2)
  invFun x i := (x.1 i, x.2 i)
  left_inv _ := funext (fun _ => rfl)
  right_inv _ := rfl

/-- Keep the high digits prime by prime and read the low digits modulo q. -/
def splitResidue {M q : ℕ} [NeZero M] [NeZero q] (hd : q ∣ M) :
    ZMod M ≃ ZMod q × (∀ p : PrimeIndex M, Fin (upperPower q p)) :=
  (primeDigits (NeZero.ne M) (dvd_refl M)).trans
    ((Equiv.piCongrRight (localSplit hd)).trans
      ((transposeProd _ _).trans ((primeDigits (NeZero.ne M) hd).symm.prodCongr (Equiv.refl _))))

lemma splitResidue_read {M q : ℕ} [NeZero M] [NeZero q] (hd : q ∣ M) (z : ZMod M) :
    (splitResidue hd z).1 = ZMod.castHom hd (ZMod q) z := by
  apply (primeDigits (NeZero.ne M) hd).injective
  funext p
  apply Fin.ext
  have hh : primePower q p ∣ primePower M p :=
    ⟨upperPower q p, by rw [mul_comm, primePower_mul hd]⟩
  change (((primeDigits (NeZero.ne M) hd)
      ((primeDigits (NeZero.ne M) hd).symm
        (fun p => (localSplit hd p (primeDigits (NeZero.ne M) (dvd_refl M) z p)).1))) p).val =
          (ZMod.castHom hd (ZMod q) z).val % primePower q p
  rw [Equiv.apply_symm_apply, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast]
  change (z.val % primePower M p) % primePower q p =
    z.val % q % primePower q p
  rw [Nat.mod_mod_of_dvd _ hh, Nat.mod_mod_of_dvd _ (primePower_dvd (NeZero.ne q) p)]

def overwriteResidue {M q : ℕ} [NeZero M] [NeZero q] (hd : q ∣ M)
    (a : ZMod q) (z : ZMod M) : ZMod M :=
  (splitResidue hd).symm (a, (splitResidue hd z).2)

lemma overwriteResidue_step {M q : ℕ} [NeZero M] [NeZero q] (hd : q ∣ M)
    (a : ZMod q) (z : ZMod M) (p : PrimeIndex M) :
    (overwriteResidue hd a z).val % primePower M p =
      a.val % primePower q p + primePower q p *
        (z.val % primePower M p / primePower q p) := by
  change ((primeDigits (NeZero.ne M) (dvd_refl M)
    ((primeDigits (NeZero.ne M) (dvd_refl M)).symm (fun p =>
      (localSplit hd p).symm (primeDigits (NeZero.ne M) hd a p,
        (localSplit hd p (primeDigits (NeZero.ne M) (dvd_refl M) z p)).2))) p).val) = _
  rw [Equiv.apply_symm_apply]
  exact overwrite_value _ _

lemma overwriteResidue_preserves {M q r : ℕ} [NeZero M] [NeZero q] [NeZero r]
    (hq : q ∣ M) (hr : r ∣ M) (a : ZMod q) (z : ZMod M)
    (ha : a.val ≡ z.val [MOD q.gcd r]) :
    ZMod.castHom hr (ZMod r) (overwriteResidue hq a z) =
      ZMod.castHom hr (ZMod r) z := by
  rw [ZMod.castHom_apply, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.cast_eq_val,
    ZMod.natCast_eq_natCast_iff]
  refine modEq_of_primePowers (NeZero.ne r) (NeZero.ne M) hr fun p => ?_
  have hP : primePower r p ∣ primePower q p ∨ primePower q p ∣ primePower r p := by
    rcases le_total (r.factorization p.val) (q.factorization p.val) with h | h
    · exact Or.inl (pow_dvd_pow _ h)
    · exact Or.inr (pow_dvd_pow _ h)
  have hdiv : (primePower r p).gcd (primePower q p) ∣ q.gcd r :=
    Nat.dvd_gcd
      ((Nat.gcd_dvd_right ..).trans (primePower_dvd (NeZero.ne q) p))
      ((Nat.gcd_dvd_left ..).trans (primePower_dvd (NeZero.ne r) p))
  have hMd i [NeZero i] (hi : i ∣ M) : primePower i p ∣ primePower M p :=
    ⟨upperPower i p, by rw [mul_comm, primePower_mul hi]⟩
  let b := (primeDigits (NeZero.ne M) hq a p)
  have ha' : (b : ℕ) ≡ z.val % primePower M p [MOD (primePower r p).gcd (primePower q p)] :=
    ((Nat.mod_modEq _ _).of_dvd (Nat.gcd_dvd_right ..)).trans
      ((ha.of_dvd hdiv).trans
        ((Nat.mod_modEq _ _).of_dvd ((Nat.gcd_dvd_left ..).trans (hMd r hr))).symm)
  have hb := overwrite_preserves b ((finCongr (primePower_mul hq p).symm)
    (primeDigits (NeZero.ne M) (dvd_refl M) z p)) hP ha'
  have hh : (overwriteResidue hq a z).val % primePower M p ≡
      z.val % primePower M p [MOD primePower r p] := by
    rw [overwriteResidue_step]
    simpa only [overwrite_value, b, primeDigits_apply, finCongr_apply, Fin.val_cast] using hb
  exact (((Nat.mod_modEq _ _).of_dvd (hMd r hr)).symm.trans hh).trans
    ((Nat.mod_modEq _ _).of_dvd (hMd r hr))

end
end Height.Work8
