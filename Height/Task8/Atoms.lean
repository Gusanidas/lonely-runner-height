module

public import Height.Task8.Average
public import Height.Task8.Finite

@[expose] public section
namespace Height.Work8

open Finset MeasureTheory
open Translation
open scoped Classical
noncomputable section

variable {d m N M : ℕ} (R : Fin m → Row d)

abbrev Atom := Σ i, ZMod (R i).q

instance atomFintype : Fintype (Atom R) := by
  haveI (i : Fin m) : NeZero (R i).q := ⟨(R i).pos.ne'⟩
  exact inferInstanceAs (Fintype (Σ i, ZMod (R i).q))

def atomOffset (a : Atom R) : UnitAddCircle :=
  letI : NeZero (R a.1).q := ⟨(R a.1).pos.ne'⟩
  ZMod.toAddCircle a.2

def active (x : Torus d) (a : Atom R) : Prop :=
  phase M (R a.1) x + atomOffset R a ∈ Model.block N

def activeAtoms (x : Torus d) : Finset (Atom R) :=
  univ.filter (active (N := N) (M := M) R x)

def atomWeight (a : Atom R) : ℝ := 1 / ((R a.1).q : ℝ)

def atomEvent [NeZero M] (divides : ∀ i, (R i).q ∣ M) (a : Atom R) : Finset (Grid M d) :=
  univ.filter (fun z => readResidue (R a.1).a (divides a.1) z = a.2)

lemma active_of_grid [NeZero M] (divides : ∀ i, (R i).q ∣ M)
    (x : Torus d) (z : Grid M d) (i : Fin m) :
    phase M (R i) (x + gridPoint z) ∈ Model.block N ↔
      active (N := N) (M := M) R x ⟨i, readResidue (R i).a (divides i) z⟩ := by
  simp only [active, Work2.phase_add, phase_grid (R i) (divides i), atomOffset]

lemma atom_survivors [NeZero M] (divides : ∀ i, (R i).q ∣ M)
    (hblock : ∀ i, (R i).forbid = Model.block N) (x : Torus d) :
    survivors (atomEvent R divides) (activeAtoms (N := N) (M := M) R x) =
      univ.filter (fun z : Grid M d => x + gridPoint z ∈ formalSet M R) := by
  ext z
  simp only [mem_survivors, mem_filter, mem_univ, true_and, atomEvent, activeAtoms,
    formalSet, Set.mem_ofPred_eq, hblock]
  constructor
  · intro h i hi
    exact h ⟨i, readResidue (R i).a (divides i) z⟩
      ((active_of_grid R divides x z i).mp hi) rfl
  · rintro h ⟨i, j⟩ ha hj
    apply h i
    rw [active_of_grid R divides x z i, hj]
    exact ha

lemma sum_active_weights (x : Torus d) :
    ∑ a ∈ activeAtoms (N := N) (M := M) R x, atomWeight R a = ∑ i, Z N M (R i) x := by
  let _ (i : Fin m) : NeZero (R i).q := ⟨(R i).pos.ne'⟩
  simp only [activeAtoms, sum_filter]
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  let e : Fin (R i).q ≃ ZMod (R i).q :=
    { toFun := fun j => (j.val : ZMod (R i).q)
      invFun := fun j => ⟨j.val, j.val_lt⟩
      left_inv := fun j => Fin.ext (ZMod.val_natCast_of_lt j.isLt)
      right_inv := fun j => ZMod.natCast_zmod_val j }
  let f (j : ZMod (R i).q) : ℝ :=
    if phase M (R i) x + ZMod.toAddCircle j ∈ Model.block N then 1 / ((R i).q : ℝ) else 0
  change ∑ j, f j = _
  rw [← Equiv.sum_comp e f, Z_eq_sum, sum_div]
  apply sum_congr rfl
  intro j _
  simp only [f, e, Equiv.coe_fn_mk, ZMod.toAddCircle_natCast, residue, blockIndicator,
    Set.indicator_apply]
  split <;> simp_all

def edgeCost (edge : Atom R → Atom R → Prop) (x : Torus d) : ℝ :=
  ∑ a ∈ activeAtoms (M := M) (N := N) R x,
    atomWeight R a * load (activeAtoms (M := M) (N := N) R x) edge (atomWeight R) a

lemma pointwise_of_fresh [NeZero M] (divides : ∀ i, (R i).q ∣ M)
    (hreduced : ∀ i, reduced (R i)) (hmoving : ∀ i, 1 < (R i).q)
    (hblock : ∀ i, (R i).forbid = Model.block N) (edge : Atom R → Atom R → Prop)
    (x : Torus d)
    (hf : Fresh (activeAtoms (N := N) (M := M) R x)
      (atomEvent R divides) edge (atomWeight R)) :
    Real.exp (-3 * ∑ i, Z N M (R i) x) - 9 / 2 * edgeCost (M := M) (N := N) R edge x ≤
      safeGrid (M := M) R x := by
  have hw (a : Atom R) : 0 ≤ atomWeight R a ∧ atomWeight R a ≤ 1 / 2 := by
    have h : (2 : ℝ) ≤ (R a.1).q := by exact_mod_cast (hmoving a.1)
    exact ⟨by unfold atomWeight; positivity, one_div_le_one_div_of_le (by norm_num) h⟩
  have hm (a : Atom R) : ((atomEvent R divides a).card : ℝ) =
      atomWeight R a * Fintype.card (Grid M d) :=
    row_atom_mass (R a.1) (divides a.1) (hreduced a.1) a.2
  have hi := finite_avoidance _ _ _ _ (fun a _ => hw a) (fun a _ => hm a) hf
  rw [sum_active_weights, atom_survivors R divides hblock] at hi
  exact hi

end
end Height.Work8
