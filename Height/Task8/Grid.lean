module

public import Height.Task8.Mean
public import Mathlib.Data.Int.GCD

@[expose] public section
namespace Height.Work8

open Finset MeasureTheory
open Translation
open scoped Classical
noncomputable section

variable {d N M q : ℕ}

abbrev Grid (M d : ℕ) := Fin d → ZMod M

def gridPoint [NeZero M] (z : Grid M d) : Torus d := fun i => ZMod.toAddCircle (z i)

lemma gridPoint_torsion [NeZero M] (z : Grid M d) : M • gridPoint z = 0 := by
  ext i
  change M • ZMod.toAddCircle (z i) = 0
  rw [← map_nsmul]
  simp only [nsmul_eq_mul, ZMod.natCast_self, zero_mul, map_zero]

lemma gridPoint_surjective_torsion [NeZero M] (x : Torus d) (hx : M • x = 0) :
    ∃ z : Grid M d, gridPoint z = x := by
  have h (i : Fin d) : ∃ j : Fin M, x i = residue M j :=
    torsion_residue (NeZero.pos M) _ (congrFun hx i)
  choose j hj using h
  exact ⟨fun i => ((j i).val : ZMod M), funext fun i => (ZMod.toAddCircle_natCast _).trans (hj i).symm⟩

/-- The gcd of the coordinate magnitudes is an integral linear combination. -/
lemma gcd_combination {ι : Type*} (A : Finset ι) (a : ι → ℤ) :
    ∃ c : ι → ℤ, (∑ i ∈ A, a i * c i) = (A.gcd fun i => (a i).natAbs : ℕ) := by
  induction A using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i A hi ih =>
    obtain ⟨c, hc⟩ := ih
    let g : ℤ := (A.gcd fun j => (a j).natAbs : ℕ)
    let c' (j : ι) := if j = i then Int.gcdA (a i) g else c j * Int.gcdB (a i) g
    refine ⟨c', ?_⟩
    rw [sum_insert hi, gcd_insert]
    have hsum : (∑ j ∈ A, a j * c' j) = g * Int.gcdB (a i) g := by
      calc
        _ = ∑ j ∈ A, (a j * c j) * Int.gcdB (a i) g := by
          apply sum_congr rfl
          intro j hj
          have hji : j ≠ i := fun h => hi (h ▸ hj)
          simp [c', hji, mul_assoc]
        _ = _ := by rw [← sum_mul, hc]
    rw [hsum, show c' i = Int.gcdA (a i) g by simp [c'], ← Int.gcd_eq_gcd_ab]
    simp [Int.gcd, g]
    rfl

def readResidue (a : Vec d) (h : q ∣ M) : Grid M d →+ ZMod q where
  toFun z := ∑ i, (a i : ZMod q) * ZMod.castHom h (ZMod q) (z i)
  map_zero' := by simp
  map_add' x y := by simp only [Pi.add_apply, map_add, mul_add, sum_add_distrib]

lemma readResidue_surjective (a : Vec d) (h : q ∣ M)
    (hr : Nat.Coprime q (univ.gcd fun i => (a i).natAbs)) :
    Function.Surjective (readResidue a h) := by
  let g := (univ : Finset (Fin d)).gcd fun i => (a i).natAbs
  obtain ⟨c, hc⟩ := gcd_combination univ a
  have hcoef : ∑ i, (a i : ZMod q) * (c i : ZMod q) = (g : ZMod q) := by
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_natCast] using
      congrArg (fun n : ℤ => (n : ZMod q)) hc
  have hunit : (g : ZMod q) * (q.gcdB g : ZMod q) = 1 := by
    have he := Nat.gcd_eq_gcd_ab q g
    rw [show q.gcd g = 1 from hr] at he
    have hz := congrArg (fun j : ℤ => (j : ZMod q)) he
    simpa using hz.symm
  intro j
  choose x hx using fun i : Fin d => ZMod.castHom_surjective h
    ((c i : ZMod q) * ((q.gcdB g : ZMod q) * j))
  refine ⟨x, ?_⟩
  change ∑ i, (a i : ZMod q) * (ZMod.castHom h (ZMod q)) (x i) = j
  simp_rw [hx, ← mul_assoc, ← sum_mul]
  rw [hcoef, hunit, one_mul]

lemma toAddCircle_castHom [NeZero M] [NeZero q] (h : q ∣ M) (j : ZMod M) :
    (M / q) • ZMod.toAddCircle j = ZMod.toAddCircle (ZMod.castHom h (ZMod q) j) := by
  obtain ⟨k, rfl⟩ := ZMod.intCast_surjective j
  rw [map_intCast (ZMod.castHom h (ZMod q)), ZMod.toAddCircle_intCast, ZMod.toAddCircle_intCast, ← AddCircle.coe_nsmul]
  congr 1
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne q
  have hM : (M : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne M
  have he : (q : ℝ) * ((M / q : ℕ) : ℝ) = M := by
    exact_mod_cast Nat.mul_div_cancel' h
  rw [nsmul_eq_mul]
  field_simp
  linear_combination (k : ℝ) * he

lemma phase_grid [NeZero M] (r : Row d) (h : r.q ∣ M) (z : Grid M d) :
    phase M r (gridPoint z) =
      let _ : NeZero r.q := ⟨r.pos.ne'⟩
      ZMod.toAddCircle (readResidue r.a h z) := by
  let _ : NeZero r.q := ⟨r.pos.ne'⟩
  rw [phase, smul_sum]
  simp only [gridPoint, readResidue, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_sum,
    ← zsmul_eq_mul, map_zsmul]
  refine sum_congr rfl fun i _ => ?_
  rw [smul_comm (M / r.q), toAddCircle_castHom h]

/-- A surjective additive readout gives all its fibres the same size. -/
lemma card_readout_fiber {G H : Type*} [AddGroup G] [AddGroup H] [Fintype G]
    [Fintype H] (f : G →+ H) (hf : Function.Surjective f) (a : H) :
    ({x : G | f x = a} : Finset G).card * Fintype.card H = Fintype.card G := by
  have he (b : H) : ({x : G | f x = b} : Finset G).card =
      ({x : G | f x = a} : Finset G).card := by
    obtain ⟨v, hv⟩ := hf (a - b)
    refine card_bij' (fun x _ => v + x) (fun x _ => -v + x) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      rw [map_add, hv, hx, sub_add_cancel]
    · intro x hx
      simp only [mem_filter, mem_univ, true_and] at hx ⊢
      rw [map_add, map_neg, hv, hx, neg_sub, sub_add_cancel]
    · simp
    · simp
  have hcard := card_eq_sum_card_fiberwise (s := (univ : Finset G)) (t := (univ : Finset H))
    (f := f) (fun x _ => mem_univ (f x))
  simp only [card_univ, he, sum_const, nsmul_eq_mul] at hcard
  rw [mul_comm]
  exact hcard.symm

lemma row_atom_mass [NeZero M] (r : Row d) (h : r.q ∣ M) (hr : reduced r)
    (j : ZMod r.q) :
    (({z : Grid M d | readResidue r.a h z = j} : Finset (Grid M d)).card : ℝ) =
      (1 / (r.q : ℝ)) * Fintype.card (Grid M d) := by
  let _ : NeZero r.q := ⟨r.pos.ne'⟩
  have hcard := card_readout_fiber (readResidue r.a h) (readResidue_surjective r.a h hr) j
  rw [ZMod.card r.q] at hcard
  have he := congrArg (fun n : ℕ => (n : ℝ)) hcard
  push_cast at he
  rw [one_div, inv_mul_eq_div, eq_div_iff (by exact_mod_cast r.pos.ne')]
  convert he using 3
  congr 1
  ext z
  simp

lemma Z_grid [NeZero M] (r : Row d) (h : r.q ∣ M) (hr : reduced r) (x : Torus d) :
    (({z : Grid M d | phase M r (x + gridPoint z) ∈ Model.block N} :
      Finset (Grid M d)).card : ℝ) / Fintype.card (Grid M d) = Z N M r x := by
  let _ : NeZero r.q := ⟨r.pos.ne'⟩
  let good : Finset (ZMod r.q) :=
    univ.filter fun j => phase M r x + ZMod.toAddCircle j ∈ Model.block N
  let A : Finset (Grid M d) :=
    univ.filter fun z => phase M r (x + gridPoint z) ∈ Model.block N
  have hA (z : Grid M d) : z ∈ A ↔ readResidue r.a h z ∈ good := by
    simp [A, good, Work2.phase_add, phase_grid r h]
  have hs := card_eq_sum_card_fiberwise (s := A) (t := good) (f := readResidue r.a h)
    (fun z hz => (hA z).mp hz)
  have hf (j : ZMod r.q) (hj : j ∈ good) :
      (A.filter fun z => readResidue r.a h z = j) =
        (univ.filter fun z => readResidue r.a h z = j) := by
    ext z
    simp only [mem_filter, mem_univ, true_and, hA]
    exact ⟨And.right, fun he => ⟨by rwa [he], he⟩⟩
  have hcast : (A.card : ℝ) = ∑ j ∈ good, (({z ∈ A | readResidue r.a h z = j}).card : ℝ) := by
    exact_mod_cast hs
  have hcount :
      good.card = (univ.filter fun j : Fin r.q =>
        ‖phase M r x + residue r.q j‖ ≤ 1 / (N : ℝ)).card := by
    refine card_bij' (fun j _ => ⟨j.val, j.val_lt⟩) (fun j _ => (j.val : ZMod r.q)) ?_ ?_ ?_ ?_
    · intro j hj
      simpa [good, ZMod.toAddCircle_apply, Model.block, residue] using hj
    · intro j hj
      simpa [good, ZMod.toAddCircle_natCast, Model.block, residue] using hj
    · simp
    · intro j _
      exact Fin.ext (ZMod.val_natCast_of_lt j.isLt)
  change (A.card : ℝ) / Fintype.card (Grid M d) = _
  rw [hcast, sum_congr rfl (fun j hj => by rw [hf j hj, row_atom_mass r h hr]), sum_const,
    nsmul_eq_mul, ← mul_assoc, mul_div_cancel_right₀]
  · rw [hcount, mul_one_div]
    rfl
  · exact_mod_cast (Fintype.card_pos (α := Grid M d)).ne'

end
end Height.Work8
