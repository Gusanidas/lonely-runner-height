module

public import Height.Task8.Grid
public import Height.Task8.Joint

@[expose] public section
namespace Height.Work8

open Finset MeasureTheory
open scoped Classical
noncomputable section

variable {d : ℕ}

def primitive (u : Vec d) : Prop := (univ.gcd fun i => (u i).natAbs) = 1

lemma primitive_coefficients {u : Vec d} (hu : primitive u) :
    ∃ c : Vec d, dot u c = 1 := by
  unfold primitive at hu
  obtain ⟨c, hc⟩ := gcd_combination univ u
  exact ⟨c, by simpa [dot, hu] using hc⟩

lemma gcd_scale (k : ℤ) (u : Vec d) :
    (univ.gcd fun i => (k * u i).natAbs) = k.natAbs * (univ.gcd fun i => (u i).natAbs) := by
  simp_rw [Int.natAbs_mul]
  simp [Finset.gcd_mul_left]

lemma factor_direction (a : Vec d) (ha : a ≠ 0) :
    ∃ (k : ℤ) (u : Vec d), 0 < k ∧ primitive u ∧ ∀ i, a i = k * u i := by
  let g := univ.gcd fun i => (a i).natAbs
  have hg : g ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp ha
    refine gcd_ne_zero_iff.mpr ⟨i, mem_univ _, ?_⟩
    simpa using hi
  have hd (i : Fin d) : (g : ℤ) ∣ a i :=
    Int.natCast_dvd.mpr (gcd_dvd (mem_univ i))
  let u (i : Fin d) := a i / (g : ℤ)
  have he (i : Fin d) : a i = (g : ℤ) * u i :=
    (Int.mul_ediv_cancel' (hd i)).symm
  have h := gcd_scale (g : ℤ) u
  simp only [← he, Int.natAbs_natCast] at h
  have hg1 : g = g * (univ.gcd fun i => (u i).natAbs) := h
  refine ⟨g, u, by exact_mod_cast Nat.pos_of_ne_zero hg, ?_, he⟩
  exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hg)
    (hg1.symm.trans (Nat.mul_one _).symm)

lemma parallel_multiple {u a : Vec d} (hu : primitive u) (h : ¬ transverse u a) :
    ∃ k : ℤ, ∀ i, a i = k * u i := by
  obtain ⟨c, hc⟩ := primitive_coefficients hu
  refine ⟨dot a c, fun i => ?_⟩
  have hh (j : Fin d) : u j * a i = u i * a j := by
    by_contra! hn
    exact h ⟨j, i, hn⟩
  calc
    a i = dot u c * a i := by rw [hc, one_mul]
    _ = ∑ j, (u j * a i) * c j := by unfold dot; rw [sum_mul]; apply sum_congr rfl; intros; ring
    _ = ∑ j, u i * (a j * c j) := by simp_rw [hh, mul_assoc]
    _ = dot a c * u i := by rw [← mul_sum, dot, mul_comm (u i)]

lemma reduced_scalar {r : Row d} {k : ℤ} {u : Vec d} (hu : primitive u)
    (h : ∀ i, r.a i = k * u i) (hr : Translation.reduced r) :
    Nat.Coprime r.q k.natAbs := by
  unfold primitive at hu
  unfold Translation.reduced at hr
  simp only [h, gcd_scale, hu, mul_one] at hr
  exact hr

lemma phase_of_scalar {r : Row d} {u : Vec d} {k : ℤ} {M : ℕ}
    (h : ∀ i, r.a i = k * u i) (x : Torus d) :
    phase M r x = ((M / r.q : ℕ) * k : ℤ) • direction u x := by
  simp only [phase, direction, h, mul_smul, natCast_zsmul, smul_sum]

lemma primitive_direction_uniform {u : Vec d} (hu : primitive u) :
    MeasurePreserving (direction u) volume volume := by
  let f : Torus d →+ UnitAddCircle :=
    { toFun := direction u
      map_zero' := by simp [direction]
      map_add' := direction_add u }
  have hcont : Continuous (direction u) := by unfold direction; fun_prop
  refine AddMonoidHom.measurePreserving (f := f) hcont ?_ ?_
  · obtain ⟨c, hc⟩ := primitive_coefficients hu
    intro t
    refine ⟨fun i => c i • t, ?_⟩
    change (∑ i, u i • c i • t) = t
    simp only [← mul_smul, ← sum_smul]
    change dot u c • t = t
    rw [hc, one_smul]
  · rw [volume_pi, Measure.pi_univ]
    simp [AddCircle.measure_univ]

end
end Height.Work8
