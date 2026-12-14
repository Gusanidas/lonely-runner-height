module

public import Height.Round2
public import Height.Task5.Projection
public import Height.Task5.Averaging
public import Height.Task2.Boundary
public import StructuredSubset.Height.Plane
public import StructuredSubset.Height.Grid

@[expose] public section

/-! Lemma 4.3. Choose one prime for each strict slack and use its translated
planes to bound the Haar measure of the avoidance set. -/

noncomputable section
namespace Height.Work5

open Filter MeasureTheory Finset StructuredSubset
open scoped Classical Height.Work2

variable {d m : ℕ}

private lemma closure_mass (r : Row d) :
    volume.real (closure r.forbid) = volume.real r.forbid := by
  have hn : volume (frontier r.forbid) = 0 :=
    measure_mono_null r.boundary (r.ends.finite_toSet.measure_zero volume)
  simp only [Measure.real, measure_closure_of_null_frontier hn]

/-- Spend a total of at most z-y on the errors in the grid densities. -/
private lemma strip_conditions {p : ℕ} {y z : ℝ} (hp : 0 < (p : ℝ))
    (hy : 0 < y) (hyz : y < z) (hlarge : (m : ℝ) + 2 < (z-y)*p)
    (mass : Fin m → ℝ) (hmax : ∀ i, mass i ≤ 1-z)
    (hsum : ∑ i, mass i ≤ 2*(1-z)) (n : Fin m → ℕ)
    (hn : ∀ i, (n i : ℝ) < (mass i + (z-y)/((m : ℝ)+1))*p) :
    let l := ⌊y*(p:ℝ)⌋₊
    (∀ i, n i + l < p) ∧ (∑ i, n i) + 2*l < 2*p-2 ∧
      (∑ i, n i) + m + 2*l ≤ 2*p+1 := by
  let l := ⌊y*(p:ℝ)⌋₊
  let δ := (z-y)/((m:ℝ)+1)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hyz) (by positivity)
  have hδm : (m:ℝ)*δ ≤ z-y := by
    have h : ((m:ℝ)+1)*δ = z-y := by
      dsimp [δ]
      field_simp
    nlinarith
  have hδone : δ ≤ z-y := by
    apply div_le_self (sub_nonneg.mpr hyz.le)
    exact le_add_of_nonneg_left (Nat.cast_nonneg m)
  have hl : (l:ℝ) ≤ y*p := Nat.floor_le (by positivity)
  have h1 (i : Fin m) : (n i : ℝ) + l < p := by
    have hle := mul_le_mul_of_nonneg_right (hmax i) hp.le
    have hle' := mul_le_mul_of_nonneg_right hδone hp.le
    nlinarith [hn i]
  have ht : (∑ i, (n i : ℝ)) ≤ (∑ i, mass i) * p + ((m:ℝ)*δ)*p := by
    calc
      _ ≤ ∑ i, (mass i + δ)*p := sum_le_sum fun i _ => (hn i).le
      _ = _ := by simp [add_mul, sum_add_distrib, sum_mul, mul_assoc]
  have hD : (∑ i, (n i : ℝ)) + 2*l ≤ (2-(z-y))*p := by
    have hle := mul_le_mul_of_nonneg_right hsum hp.le
    have hle' := mul_le_mul_of_nonneg_right hδm hp.le
    nlinarith
  have h2 : (∑ i, (n i : ℝ)) + 2*l + 2 < 2*p := by
    have hm : (0:ℝ) ≤ m := by positivity
    nlinarith only [hD, hlarge, hm]
  have h3 : (∑ i, (n i : ℝ)) + m + 2*l ≤ 2*p+1 := by nlinarith only [hD, hlarge]
  have h2' : (∑ i, n i) + 2*l + 2 < 2*p := by exact_mod_cast h2
  exact ⟨fun i => by exact_mod_cast h1 i, by omega, by exact_mod_cast h3⟩

private def gridShift {p : ℕ} [NeZero p] (u v : Vec d)
    (w : ZMod p × ZMod p) : Torus d :=
  fun k => ZMod.toAddCircle ((u k : ZMod p)*w.1 + (v k : ZMod p)*w.2)

private lemma direction_gridShift {p : ℕ} [NeZero p] (a u v : Vec d)
    (w : ZMod p × ZMod p) :
    direction a (gridShift u v w) =
      ZMod.toAddCircle ((dot a u : ZMod p)*w.1 + (dot a v : ZMod p)*w.2) := by
  simp only [direction, gridShift, ← map_zsmul, ← map_sum, zsmul_eq_mul,
    mul_add, ← mul_assoc, sum_add_distrib, ← sum_mul, dot, Int.cast_sum, Int.cast_mul]

private lemma below_slack (R : Fin m → Row d) {y z : ℝ}
    (hq : ∀ i, (R i).q = 1)
    (hpair : ∀ i j, i ≠ j → transverse (R i).a (R j).a)
    (hy : 0 < y) (hyz : y < z)
    (hmax : ∀ i, volume.real (R i).forbid ≤ 1-z)
    (hsum : (∑ i, volume.real (R i).forbid) ≤ 2*(1-z)) :
    y^2 ≤ volume.real (formalSet 1 R) := by
  let mass (i : Fin m) := volume.real (R i).forbid
  let δ := (z-y)/((m:ℝ)+1)
  have hδ : 0 < δ := div_pos (sub_pos.mpr hyz) (by positivity)
  obtain ⟨u, v, hu, huv⟩ := integer_projection (fun i => (R i).a) (fun i => (R i).nz) hpair
  have he := eventually_projected (fun i => (R i).a) u v hu huv
  have hg : ∀ᶠ p : ℕ in atTop, ∀ i : Fin m, ∀ [NeZero p], ∀ x : UnitAddCircle,
      ((Strips.gridHits (R i).forbid p x).card : ℝ) < (mass i + δ)*p := by
    refine eventually_all.mpr fun i => Strips.grid_upper ?_
    rw [closure_mass (R i)]
    exact lt_add_of_pos_right _ hδ
  have hlarge : ∀ᶠ p : ℕ in atTop, (m:ℝ)+2 < (z-y)*(p:ℝ) :=
    (tendsto_natCast_atTop_atTop.const_mul_atTop (sub_pos.mpr hyz)).eventually
      (eventually_gt_atTop _)
  obtain ⟨P, hP⟩ := eventually_atTop.mp (he.and (hg.and ((eventually_gt_atTop m).and hlarge)))
  obtain ⟨p, hpP, hprime⟩ := Nat.exists_infinite_primes P
  let _ : Fact p.Prime := ⟨hprime⟩
  have hp : 0 < (p : ℝ) := by exact_mod_cast hprime.pos
  obtain ⟨⟨ha, hab⟩, hgrid, hmp, hpLarge⟩ := hP p hpP
  let l := ⌊y*(p:ℝ)⌋₊
  let a (i : Fin m) : ZMod p := dot (R i).a u
  let b (i : Fin m) : ZMod p := dot (R i).a v
  let E (x : Torus d) (i : Fin m) := Strips.gridHits (R i).forbid p (phase 1 (R i) x)
  have hphase (x : Torus d) (w : ZMod p × ZMod p) (i : Fin m) :
      phase 1 (R i) (x + gridShift u v w) =
        phase 1 (R i) x + ZMod.toAddCircle (a i * w.1 + b i * w.2) := by
    rw [Work2.phase_add]
    simp only [phase, hq i, Nat.div_one, one_smul]
    exact congrArg (direction (R i).a x + ·) (direction_gridShift (R i).a u v w)
  have hcount (x : Torus d) : (l+1)*(l+2) ≤
      (univ.filter fun w => x + gridShift (p := p) u v w ∈ formalSet 1 R).card := by
    rcases strip_conditions hp hy hyz hpLarge mass hmax hsum (fun i => (E x i).card)
        (fun i => hgrid i (phase 1 (R i) x)) with ⟨h1, h2, h3⟩
    have hc := FinitePlane.strip_count p m hmp a b (fun i => Or.inl (ha i)) hab (E x) l h1 h2 h3
    have hset : avoiding a b (E x) =
        univ.filter fun w => x + gridShift (p := p) u v w ∈ formalSet 1 R := by
      ext w
      simp only [avoiding, E, mem_filter, mem_univ, true_and, Strips.mem_gridHits,
        formalSet, Set.mem_ofPred_eq, hphase]
    rwa [← hset]
  have hv := average_translates (gridShift u v (p := p)) (Work2.formal_meas 1 R)
    (c := ((l+1)*(l+2) : ℕ)) (fun x => by exact_mod_cast hcount x)
  have hv' : ((l:ℝ)+1)*((l:ℝ)+2) ≤ (p:ℝ)^2 * volume.real (formalSet 1 R) := by
    simpa [Fintype.card_prod, ZMod.card, pow_two] using hv
  have hl : y*(p:ℝ) < (l:ℝ)+1 := Nat.lt_floor_add_one _
  have hy0 : 0 ≤ y*(p:ℝ) := by positivity
  have hs : (y*(p:ℝ))^2 ≤ (p:ℝ)^2 * volume.real (formalSet 1 R) := by
    rw [pow_two]
    exact (mul_le_mul hl.le (by linarith) hy0 (by positivity)).trans hv'
  rw [mul_pow, mul_comm (y^2)] at hs
  exact le_of_mul_le_mul_left hs (sq_pos_of_pos hp)

/-- The sharp strip bound for grouped denominator-one rows. -/
theorem result : Height.Task5 := by
  intro d m R z hq hpair hz hmax hsum
  by_cases hm : m = 0
  · subst m
    have hzu : z ≤ 1 := by simp at hsum; linarith
    have hS : formalSet 1 R = Set.univ := by ext x; simp [formalSet]
    rw [hS, probReal_univ]
    nlinarith [mul_nonneg hz (sub_nonneg.mpr hzu)]
  by_cases hz0 : z = 0
  · simp [hz0]
  have hzpos := lt_of_le_of_ne hz (Ne.symm hz0)
  by_contra! h
  let A := volume.real (formalSet 1 R)
  have hlt : Real.sqrt A < z := (Real.sqrt_lt' hzpos).mpr h
  let y := (Real.sqrt A + z)/2
  have hys : Real.sqrt A < y := by dsimp [y]; linarith
  have hyz : y < z := by dsimp [y]; linarith
  have hy : 0 < y := (Real.sqrt_nonneg A).trans_lt hys
  exact ((Real.sqrt_lt' hy).mp hys).not_ge (below_slack R hq hpair hy hyz hmax hsum)

end Height.Work5
