module

public import Height.Task8.Finite

@[expose] public section
namespace Height.Work8

open Finset
open scoped Classical
noncomputable section

variable {Ω ι D H : Type*} [Fintype Ω] [Fintype D]

/-- A fixed digit value has uniform law under a bijective decomposition into
    prescribed digits and remaining coordinates. -/
lemma overwrite_fiber_card (e : Ω ≃ D × H) (a : D) (F : Finset Ω)
    (hF : ∀ x, x ∈ F ↔ (e x).1 = a) :
    Fintype.card D * F.card = Fintype.card Ω := by
  let g : D × ↥F ≃ Ω :=
    { toFun := fun p => e.symm (p.1, (e p.2).2)
      invFun := fun x => ((e x).1, ⟨e.symm (a, (e x).2), (hF _).mpr (by simp)⟩)
      left_inv := fun ⟨b, x⟩ => by
        simp only [Equiv.apply_symm_apply]
        congr 1
        apply Subtype.ext
        change e.symm (a, (e x).2) = x
        rw [Equiv.symm_apply_eq]
        exact Prod.ext ((hF _).mp x.property).symm rfl
      right_inv := fun x => by simp }
  simpa using Fintype.card_congr g

/-- Overwriting a prescribed digit block can only reduce the number of ways
    to avoid tests whose satisfied instances are preserved by the overwrite. -/
lemma overwrite_conditioning (e : Ω ≃ D × H) (a : D) (F : ι → Finset Ω)
    (i : ι) (A : Finset ι)
    (hF : ∀ x, x ∈ F i ↔ (e x).1 = a)
    (preserve : ∀ j ∈ A, ∀ x, x ∈ F j → e.symm (a, (e x).2) ∈ F j) :
    ((survivors F A ∩ F i).card : ℝ) ≤
      (1 / Fintype.card D) * (survivors F A).card := by
  let B := survivors F A ∩ F i
  let S := survivors F A
  have hs (b : D) (z : ↥B) : e.symm (b, (e z).2) ∈ S := by
    refine mem_survivors.mpr fun j hj hz => ?_
    have hzi := (hF z).mp (mem_inter.mp z.property).2
    have he : e.symm (a, (e z).2) = z := by
      rw [Equiv.symm_apply_eq]
      exact Prod.ext hzi.symm rfl
    have hh := preserve j hj _ hz
    rw [Equiv.apply_symm_apply, he] at hh
    exact mem_survivors.mp (mem_inter.mp z.property).1 j hj hh
  let g : D × ↥B → ↥S := fun p => ⟨e.symm (p.1, (e p.2).2), hs p.1 p.2⟩
  have hg : Function.Injective g := by
    rintro ⟨b, z⟩ ⟨b', z'⟩ he
    have he' : (b, (e z).2) = (b', (e z').2) := e.symm.injective (congrArg Subtype.val he)
    obtain ⟨hfirst, hsecond⟩ := Prod.mk.inj he'
    refine Prod.ext hfirst (Subtype.ext (e.injective ?_))
    exact Prod.ext (((hF _).mp (mem_inter.mp z.property).2).trans
      ((hF _).mp (mem_inter.mp z'.property).2).symm) hsecond
  have h := Fintype.card_le_of_injective g hg
  simp only [Fintype.card_prod, Fintype.card_coe] at h
  have : Nonempty D := ⟨a⟩
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (by exact_mod_cast Fintype.card_pos (α := D)),
    mul_comm]
  exact_mod_cast h

end
end Height.Work8
