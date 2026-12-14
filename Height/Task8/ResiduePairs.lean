module

public import Height.Task8.Grid
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section
namespace Height.Work8

open Finset
open scoped Classical
noncomputable section

variable {q r M : ℕ}

def differenceResidue (q r : ℕ) : ZMod q × ZMod r →+ ZMod (q.gcd r) :=
  ((ZMod.castHom (Nat.gcd_dvd_left q r) _).toAddMonoidHom.comp (AddMonoidHom.fst _ _)) -
    ((ZMod.castHom (Nat.gcd_dvd_right q r) _).toAddMonoidHom.comp (AddMonoidHom.snd _ _))

lemma differenceResidue_surjective :
    Function.Surjective (differenceResidue q r) := by
  intro z
  obtain ⟨a, ha⟩ := ZMod.castHom_surjective (Nat.gcd_dvd_left q r) z
  exact ⟨⟨a, 0⟩, by simpa [differenceResidue] using ha⟩

/-- Exactly q*r/gcd(q,r) labelled pairs give any fixed difference class. -/
lemma differenceResidue_mass [NeZero q] [NeZero r] (z : ZMod (q.gcd r)) :
    (univ.filter (fun p : ZMod q × ZMod r => differenceResidue q r p = z)).card *
      q.gcd r = q * r := by
  let _ : NeZero (q.gcd r) := ⟨Nat.gcd_ne_zero_left (NeZero.ne q)⟩
  have h := card_readout_fiber (differenceResidue q r) differenceResidue_surjective z
  rw [Fintype.card_prod, ZMod.card, ZMod.card, ZMod.card] at h
  convert h using 2
  congr 1
  ext p
  simp

lemma differenceResidue_zero_iff [NeZero q] [NeZero r] {a : ZMod q} {b : ZMod r} :
    differenceResidue q r (a,b) = 0 ↔ a.val ≡ b.val [MOD q.gcd r] := by
  change ZMod.castHom (Nat.gcd_dvd_left q r) (ZMod (q.gcd r)) a -
    ZMod.castHom (Nat.gcd_dvd_right q r) (ZMod (q.gcd r)) b = 0 ↔ _
  simp only [sub_eq_zero, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_natCast_iff]

/-- The zero class is exactly compatibility of the two congruences on the
    common period. -/
lemma differenceResidue_zero_iff_exists [NeZero M] [NeZero q] [NeZero r]
    (hq : q ∣ M) (hr : r ∣ M) {a : ZMod q} {b : ZMod r} :
    differenceResidue q r (a,b) = 0 ↔ ∃ z : ZMod M,
      ZMod.castHom hq (ZMod q) z = a ∧ ZMod.castHom hr (ZMod r) z = b := by
  rw [differenceResidue_zero_iff]
  constructor
  · intro h
    obtain ⟨k, hka, hkb⟩ := Nat.chineseRemainder' h
    refine ⟨(k : ZMod M), ?_, ?_⟩
    · rw [map_natCast, ← ZMod.natCast_zmod_val a]
      exact (ZMod.natCast_eq_natCast_iff ..).mpr hka
    · rw [map_natCast, ← ZMod.natCast_zmod_val b]
      exact (ZMod.natCast_eq_natCast_iff ..).mpr hkb
  · rintro ⟨z, hzq, hzr⟩
    have hqa : z.val ≡ a.val [MOD q] := by
      rwa [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, ← ZMod.cast_eq_val]
    have hrb : z.val ≡ b.val [MOD r] := by
      rwa [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, ← ZMod.cast_eq_val]
    exact (hqa.of_dvd (Nat.gcd_dvd_left _ _)).symm.trans
      (hrb.of_dvd (Nat.gcd_dvd_right _ _))

lemma scaled_frequency_gcd {M q k : ℕ} (hq : q ∣ M) (hk : q.Coprime k) :
    M.gcd ((M / q) * k) = M / q := by
  conv_lhs => arg 1; rw [← Nat.div_mul_cancel hq]
  rw [Nat.gcd_mul_left, show q.gcd k = 1 from hk, mul_one]

lemma gcd_lcm_frequencies {M q r k l : ℕ} (hM : 0 < M) (hk : 0 < k) (hl : 0 < l)
    (hq : q ∣ M) (hr : r ∣ M) (hqk : q.Coprime k) (hrl : r.Coprime l) :
    M.gcd (((M / q) * k).lcm ((M / r) * l)) = M / (q.gcd r) := by
  have hqpos : 0 < q := Nat.pos_of_dvd_of_pos hq hM
  have hrpos : 0 < r := Nat.pos_of_dvd_of_pos hr hM
  let a := (M / q) * k
  let b := (M / r) * l
  have ha : 0 < a := Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hM hq) hqpos) hk
  have hb : 0 < b := Nat.mul_pos (Nat.div_pos (Nat.le_of_dvd hM hr) hrpos) hl
  change M.gcd (a.lcm b) = _
  rw [← Nat.div_lcm_eq_div_gcd hq hr, ← scaled_frequency_gcd hq hqk,
    ← scaled_frequency_gcd hr hrl]
  change M.gcd (a.lcm b) = (M.gcd a).lcm (M.gcd b)
  have hMa := Nat.gcd_ne_zero_left (m := M) (n := a) hM.ne'
  have hMb := Nat.gcd_ne_zero_left (m := M) (n := b) hM.ne'
  have hab : a.lcm b ≠ 0 := Nat.lcm_ne_zero ha.ne' hb.ne'
  apply Nat.eq_of_factorization_eq (Nat.gcd_ne_zero_left hM.ne')
    (Nat.lcm_ne_zero hMa hMb)
  rw [Nat.factorization_gcd hM.ne' hab, Nat.factorization_lcm ha.ne' hb.ne',
    Nat.factorization_lcm hMa hMb, Nat.factorization_gcd hM.ne' ha.ne',
    Nat.factorization_gcd hM.ne' hb.ne']
  intro p
  simp only [Finsupp.inf_apply, Finsupp.sup_apply, inf_sup_left]

lemma sum_readout_average {G H : Type*} [AddGroup G] [AddGroup H] [Fintype G] [Fintype H]
    (φ : G →+ H) (hφ : Function.Surjective φ) (f : H → ℝ) :
    (∑ x : G, f (φ x)) / Fintype.card G = (∑ y : H, f y) / Fintype.card H := by
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos (α := G)
  have hH : (0 : ℝ) < Fintype.card H := by exact_mod_cast Fintype.card_pos (α := H)
  rw [div_eq_div_iff hG.ne' hH.ne']
  have hs := sum_fiberwise_of_maps_to
    (s := (univ : Finset G)) (t := (univ : Finset H)) (g := φ)
    (fun x _ => mem_univ (φ x)) (fun x => f (φ x))
  rw [← hs, sum_mul, sum_mul]
  apply sum_congr rfl
  intro y _
  have hconst : ∑ x ∈ univ.filter (fun x => φ x = y), f (φ x) =
      ((univ.filter (fun x => φ x = y)).card : ℝ) * f y := by
    rw [sum_congr rfl (fun x hx => by rw [(mem_filter.mp hx).2]), sum_const, nsmul_eq_mul]
  rw [hconst, mul_right_comm]
  have hcard := congrArg (fun n : ℕ => (n : ℝ)) (card_readout_fiber φ hφ y)
  push_cast at hcard
  have hEq : ((univ.filter (fun x => φ x = y)).card : ℝ) * Fintype.card H = Fintype.card G := by
    convert hcard using 3
  rw [hEq, mul_comm]

end
end Height.Work8
