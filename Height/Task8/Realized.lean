module

public import Height.Task8.Atoms
public import Height.Task8.PrimeGrid
public import Height.Task8.Primitive

@[expose] public section
namespace Height.Work8

open Finset
open Translation
open scoped Classical
noncomputable section

variable {d m M q : ℕ}

def fullRead (u : Vec d) : Grid M d →+ ZMod M := readResidue u (dvd_refl M)

def sectionGrid (c : Vec d) (v : ZMod M) : Grid M d := fun i => (c i : ZMod M) * v

lemma readResidue_cast (u : Vec d) (hd : q ∣ M) (x : Grid M d) :
    readResidue u hd x = ZMod.castHom hd (ZMod q) (fullRead u x) := by
  simp only [readResidue, fullRead, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sum, map_mul,
    map_intCast, ZMod.castHom_self, RingHom.id_apply]

lemma readResidue_scale {a u : Vec d} {k : ℤ} (hk : ∀ i, a i = k * u i)
    (hd : q ∣ M) (x : Grid M d) :
    readResidue a hd x = (k : ZMod q) * readResidue u hd x := by
  simp only [readResidue, AddMonoidHom.coe_mk, ZeroHom.coe_mk, hk, Int.cast_mul, mul_sum,
    mul_assoc]

lemma fullRead_section {u c : Vec d} (hc : dot u c = 1) (v : ZMod M) :
    fullRead u (sectionGrid c v) = v := by
  have he : ∑ i, (u i : ZMod M) * (c i : ZMod M) = 1 := by
    simpa only [dot, Int.cast_sum, Int.cast_mul, Int.cast_one] using
      congrArg (fun k : ℤ => (k : ZMod M)) hc
  simp only [fullRead, readResidue, sectionGrid, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    ZMod.castHom_self, RingHom.id_apply, ← mul_assoc, ← sum_mul, he, one_mul]

def readSplit (u c : Vec d) (hc : dot u c = 1) :
    Grid M d ≃ ZMod M × {z : Grid M d // fullRead u z = 0} where
  toFun x := (fullRead u x, ⟨x - sectionGrid c (fullRead u x), by
    rw [map_sub, fullRead_section hc, sub_self]⟩)
  invFun z := z.2 + sectionGrid c z.1
  left_inv x := sub_add_cancel _ _
  right_inv z := by
    have h : fullRead u ((z.2 : Grid M d) + sectionGrid c z.1) = z.1 := by
      rw [map_add, z.2.property, fullRead_section hc, zero_add]
    exact Prod.ext h (Subtype.ext (by simp only [h, add_sub_cancel_right]))

def readOverwrite [NeZero q] [NeZero M] (u c : Vec d) (hc : dot u c = 1) (hd : q ∣ M) :
    Grid M d ≃ ZMod q × ((∀ p : PrimeIndex M, Fin (upperPower q p)) ×
      {z : Grid M d // fullRead u z = 0}) :=
  (readSplit u c hc).trans (((splitResidue hd).prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc ..))

lemma readOverwrite_label [NeZero q] [NeZero M] {u c : Vec d} (hc : dot u c = 1)
    (hd : q ∣ M) (z : Grid M d) :
    (readOverwrite u c hc hd z).1 = readResidue u hd z := by
  change (splitResidue hd (fullRead u z)).1 = _
  rw [splitResidue_read, readResidue_cast]

lemma readOverwrite_apply [NeZero q] [NeZero M] {u c : Vec d} (hc : dot u c = 1)
    (hd : q ∣ M) (z : Grid M d) (a : ZMod q) :
    (readOverwrite u c hc hd).symm (a, (readOverwrite u c hc hd z).2) =
      z - sectionGrid c (fullRead u z) + sectionGrid c (overwriteResidue hd a (fullRead u z)) := rfl

lemma readOverwrite_coprime [NeZero q] [NeZero M] {r : ℕ} [NeZero r] {u c : Vec d}
    (hc : dot u c = 1) (hq : q ∣ M) (hr : r ∣ M) (hg : Nat.Coprime q r)
    (z : Grid M d) (a : ZMod q) (b : Vec d) :
    readResidue b hr ((readOverwrite u c hc hq).symm (a, (readOverwrite u c hc hq z).2)) =
      readResidue b hr z := by
  have hmod : a.val ≡ (fullRead u z).val [MOD q.gcd r] := by rw [show q.gcd r = 1 from hg]; exact Nat.modEq_one
  have he := overwriteResidue_preserves hq hr a (fullRead u z) hmod
  have hs : readResidue b hr (sectionGrid c (overwriteResidue hq a (fullRead u z))) =
      readResidue b hr (sectionGrid c (fullRead u z)) := by
    simp only [readResidue, sectionGrid, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_mul, he]
  rw [readOverwrite_apply, map_add, map_sub, hs, sub_add_cancel]

lemma readOverwrite_parallel [NeZero q] [NeZero M] {r : ℕ} [NeZero r] {u c : Vec d}
    (hc : dot u c = 1) (hq : q ∣ M) (hr : r ∣ M) {z w : Grid M d} {a : ZMod q}
    (hw : readResidue u hq w = a) (hz : readResidue u hr w = readResidue u hr z) :
    readResidue u hr ((readOverwrite u c hc hq).symm (a, (readOverwrite u c hc hq z).2)) =
      readResidue u hr z := by
  have hg : a.val ≡ (fullRead u z).val [MOD q.gcd r] := by
    have hwa := congrArg ZMod.val hw
    rw [readResidue_cast, ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.val_natCast] at hwa
    rw [readResidue_cast u hr w, readResidue_cast u hr z, ZMod.castHom_apply, ZMod.castHom_apply,
      ZMod.cast_eq_val, ZMod.cast_eq_val, ZMod.natCast_eq_natCast_iff] at hz
    rw [← hwa]
    exact ((Nat.mod_modEq _ _).of_dvd (Nat.gcd_dvd_left ..)).trans
      (hz.of_dvd (Nat.gcd_dvd_right ..))
  rw [readOverwrite_apply, readResidue_cast, map_add, map_sub, fullRead_section hc,
    fullRead_section hc, map_add, map_sub, overwriteResidue_preserves hq hr a (fullRead u z) hg,
    sub_add_cancel]
  exact (readResidue_cast u hr z).symm

variable (R : Fin m → Row d)

/-- Parallel atoms charge an edge only when their congruences are incompatible. -/
def shiftEdge [NeZero M] (divides : ∀ i, (R i).q ∣ M) (a b : Atom R) : Prop :=
  1 < (R a.1).q.gcd (R b.1).q ∧
    (transverse (R a.1).a (R b.1).a ∨
      Disjoint (atomEvent R divides a) (atomEvent R divides b))

lemma scalar_unit {k : ℤ} (h : Nat.Coprime q k.natAbs) : IsUnit (k : ZMod q) := by
  have hunit := (ZMod.isUnit_iff_coprime _ _).mpr h.symm
  rcases Int.natAbs_eq k with hk | hk
  · have he : (k : ZMod q) = (k.natAbs : ZMod q) := by
      simpa only [Int.cast_natCast] using congrArg (fun k : ℤ => (k : ZMod q)) hk
    rw [he]
    exact hunit
  · have he : k = -(k.natAbs : ℤ) := by omega
    rw [he, Int.cast_neg, Int.cast_natCast]
    exact hunit.neg

lemma grid_conditioning [NeZero M] (divides : ∀ i, (R i).q ∣ M)
    (hreduced : ∀ i, reduced (R i)) (K : Finset (Atom R)) :
    Fresh K (atomEvent R divides) (shiftEdge R divides) (atomWeight R) := by
  intro f _ A _ _ hneighbors
  let _ : NeZero (R f.1).q := ⟨(R f.1).pos.ne'⟩
  obtain ⟨k, u, hk, hu, hfactor⟩ := factor_direction (R f.1).a (R f.1).nz
  obtain ⟨c, hc⟩ := primitive_coefficients hu
  obtain ⟨v, hv⟩ := scalar_unit (reduced_scalar hu hfactor (hreduced f.1))
  let a := (↑(v⁻¹) : ZMod (R f.1).q) * f.2
  let e := readOverwrite u c hc (divides f.1)
  have he (z : Grid M d) : z ∈ atomEvent R divides f ↔ (e z).1 = a := by
    simp only [atomEvent, mem_filter, mem_univ, true_and, readResidue_scale hfactor,
      e, readOverwrite_label, a, ← hv]
    constructor
    · intro h
      rw [← h, ← mul_assoc, Units.inv_mul, one_mul]
    · intro h
      rw [h, ← mul_assoc, Units.mul_inv, one_mul]
  have preserve : ∀ j ∈ A, ∀ z, z ∈ atomEvent R divides j →
      e.symm (a, (e z).2) ∈ atomEvent R divides j := by
    intro j hj z hz
    let _ : NeZero (R j.1).q := ⟨(R j.1).pos.ne'⟩
    have hn := hneighbors j hj
    by_cases hg : Nat.Coprime (R f.1).q (R j.1).q
    · simpa only [e, atomEvent, mem_filter, mem_univ, true_and,
        readOverwrite_coprime hc (divides f.1) (divides j.1) hg] using hz
    · have hgt : 1 < (R f.1).q.gcd (R j.1).q :=
        lt_of_le_of_ne (Nat.one_le_iff_ne_zero.mpr (Nat.gcd_ne_zero_left (R f.1).pos.ne'))
          (Ne.symm hg)
      have ht : ¬ transverse u (R j.1).a := by
        rintro ⟨i,l,hil⟩
        apply hn ⟨hgt, Or.inl ⟨i,l,?_⟩⟩
        rw [hfactor i, hfactor l, mul_assoc, mul_assoc]
        exact fun h => hil (mul_left_cancel₀ hk.ne' h)
      obtain ⟨k', hk'⟩ := parallel_multiple hu ht
      have hdis : ¬ Disjoint (atomEvent R divides f) (atomEvent R divides j) :=
        fun h => hn ⟨hgt, Or.inr h⟩
      obtain ⟨w, hwf, hwj⟩ := not_disjoint_iff.mp hdis
      have hwa : readResidue u (divides f.1) w = a := by
        simpa only [e, readOverwrite_label] using (he w).mp hwf
      have hwz : readResidue u (divides j.1) w = readResidue u (divides j.1) z := by
        have hh : (k' : ZMod (R j.1).q) * readResidue u (divides j.1) w =
            (k' : ZMod (R j.1).q) * readResidue u (divides j.1) z := by
          simp only [atomEvent, mem_filter, mem_univ, true_and, readResidue_scale hk'] at hwj hz
          exact hwj.trans hz.symm
        obtain ⟨v', hv'⟩ := scalar_unit (reduced_scalar hu hk' (hreduced j.1))
        rw [← hv'] at hh
        have hh' := congrArg (fun x : ZMod (R j.1).q => (↑(v'⁻¹) : ZMod (R j.1).q) * x) hh
        simpa only [← mul_assoc, Units.inv_mul, one_mul] using hh'
      simp only [atomEvent, mem_filter, mem_univ, true_and, readResidue_scale hk'] at hz ⊢
      dsimp only [e]
      rw [readOverwrite_parallel hc (divides f.1) (divides j.1) hwa hwz]
      exact hz
  simpa only [atomWeight, ZMod.card] using
    overwrite_conditioning e a (atomEvent R divides) f A he preserve

end
end Height.Work8
