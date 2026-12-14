module

public import Height.Task8.Edge
public import Height.Task8.Realized
public import Height.Task8.ResiduePairs

@[expose] public section
namespace Height.Work8

open Finset MeasureTheory Translation
open scoped Classical
noncomputable section

variable {d m M q r : ℕ}

lemma parallel_congruences [NeZero M] [NeZero q] [NeZero r]
    {u : Vec d} (hu : primitive u) (hq : q ∣ M) (hr : r ∣ M)
    (a : ZMod q) (b : ZMod r) :
    (∃ z : Grid M d, readResidue u hq z = a ∧ readResidue u hr z = b) ↔
      differenceResidue q r (a,b) = 0 := by
  rw [differenceResidue_zero_iff_exists hq hr]
  constructor
  · rintro ⟨z, ha, hb⟩
    exact ⟨fullRead u z, (readResidue_cast u hq z).symm.trans ha,
      (readResidue_cast u hr z).symm.trans hb⟩
  · rintro ⟨z, ha, hb⟩
    obtain ⟨c, hc⟩ := primitive_coefficients hu
    refine ⟨sectionGrid c z, ?_, ?_⟩
    · rwa [readResidue_cast, fullRead_section hc]
    · rwa [readResidue_cast, fullRead_section hc]

def unitMultiply (v : (ZMod q)ˣ) : ZMod q ≃ ZMod q where
  toFun x := (v : ZMod q) * x
  invFun x := (↑(v⁻¹) : ZMod q) * x
  left_inv x := by dsimp; rw [← mul_assoc, Units.inv_mul, one_mul]
  right_inv x := by dsimp; rw [← mul_assoc, Units.mul_inv, one_mul]

def circlePair (N M q r : ℕ) [NeZero q] [NeZero r] (k l : ℤ) (a : ZMod q) (b : ZMod r) :
    Set UnitAddCircle :=
  {t | (((M / q : ℕ) : ℤ) * k) • t + ZMod.toAddCircle ((k : ZMod q) * a) ∈ Model.block N ∧
    (((M / r : ℕ) : ℤ) * l) • t + ZMod.toAddCircle ((l : ZMod r) * b) ∈ Model.block N}

lemma circlePair_measurable (N M q r : ℕ) [NeZero q] [NeZero r] (k l : ℤ)
    (a : ZMod q) (b : ZMod r) : MeasurableSet (circlePair N M q r k l a b) := by
  have hk : Continuous (fun t : UnitAddCircle =>
      (((M / q : ℕ) : ℤ) * k) • t + ZMod.toAddCircle ((k : ZMod q) * a)) := by fun_prop
  have hl : Continuous (fun t : UnitAddCircle =>
      (((M / r : ℕ) : ℤ) * l) • t + ZMod.toAddCircle ((l : ZMod r) * b)) := by fun_prop
  exact ((block_measurable N).preimage hk.measurable).inter
    ((block_measurable N).preimage hl.measurable)

def circleCharge (N M q r : ℕ) [NeZero q] [NeZero r] (k l : ℤ) : ℝ :=
  ∑ a : ZMod q, ∑ b : ZMod r,
    if differenceResidue q r (a,b) ≠ 0 then
      volume.real (circlePair N M q r k l a b) * (1 / (q : ℝ) * (1 / (r : ℝ)))
    else 0

/-- The parallel term depends on a single Haar-uniform primitive phase. The
    two row labels are converted to congruences in that same phase. -/
lemma parallel_charge_eq_circle {N : ℕ} [NeZero M] (R : Fin m → Row d)
    (divides : ∀ i, (R i).q ∣ M) {i j : Fin m} (hi : reduced (R i)) (hj : reduced (R j))
    (hg : 1 < (R i).q.gcd (R j).q) (ht : ¬ transverse (R i).a (R j).a)
    {u : Vec d} (hu : primitive u) {k l : ℤ}
    (hk : ∀ p, (R i).a p = k * u p) (hl : ∀ p, (R j).a p = l * u p) :
    (∫ x, pairCost (N := N) (M := M) R (shiftEdge R divides) i j x) =
      letI : NeZero (R i).q := ⟨(R i).pos.ne'⟩
      letI : NeZero (R j).q := ⟨(R j).pos.ne'⟩
      circleCharge N M (R i).q (R j).q k l := by
  let _ : NeZero (R i).q := ⟨(R i).pos.ne'⟩
  let _ : NeZero (R j).q := ⟨(R j).pos.ne'⟩
  obtain ⟨v, hv⟩ := scalar_unit (reduced_scalar hu hk hi)
  obtain ⟨w, hw⟩ := scalar_unit (reduced_scalar hu hl hj)
  let e := unitMultiply v
  let f := unitMultiply w
  let g (a : ZMod (R i).q) (b : ZMod (R j).q) (x : Torus d) :=
    if shiftEdge R divides ⟨i,a⟩ ⟨j,b⟩ then
      (pairTest (N := N) (M := M) R ⟨i,a⟩ ⟨j,b⟩).indicator
        (fun _ => atomWeight R ⟨i,a⟩ * atomWeight R ⟨j,b⟩) x
    else 0
  have hgi (a : ZMod (R i).q) (b : ZMod (R j).q) : Integrable (g a b) := by
    unfold g
    split_ifs
    · exact (integrable_const _).indicator (pairTest_measurable R _ _)
    · exact integrable_zero _ _ _
  have hEquiv (a : ZMod (R i).q) (b : ZMod (R j).q) :
      shiftEdge R divides ⟨i,e a⟩ ⟨j,f b⟩ ↔ differenceResidue (R i).q (R j).q (a,b) ≠ 0 := by
    simp only [shiftEdge, hg, true_and, ht, false_or, e, f, unitMultiply, Equiv.coe_fn_mk, ne_eq]
    rw [← parallel_congruences hu (divides i) (divides j)]
    constructor
    · intro h hz
      obtain ⟨z, ha, hb⟩ := hz
      have hz1 : z ∈ atomEvent R divides ⟨i, (v : ZMod (R i).q) * a⟩ := by
        simp [atomEvent, readResidue_scale hk, ← hv, ha]
      have hz2 : z ∈ atomEvent R divides ⟨j, (w : ZMod (R j).q) * b⟩ := by
        simp [atomEvent, readResidue_scale hl, ← hw, hb]
      exact disjoint_left.mp h hz1 hz2
    · intro h
      refine disjoint_left.mpr fun z ha hb => h ⟨z, ?_, ?_⟩
      · simp only [atomEvent, mem_filter, mem_univ, true_and, readResidue_scale hk, ← hv] at ha
        have he := congrArg (fun z : ZMod (R i).q => (↑(v⁻¹) : ZMod (R i).q) * z) ha
        simpa only [← mul_assoc, Units.inv_mul, one_mul] using he
      · simp only [atomEvent, mem_filter, mem_univ, true_and, readResidue_scale hl, ← hw] at hb
        have he := congrArg (fun z : ZMod (R j).q => (↑(w⁻¹) : ZMod (R j).q) * z) hb
        simpa only [← mul_assoc, Units.inv_mul, one_mul] using he
  change (∫ x, ∑ a, ∑ b, g a b x) = _
  rw [integral_finsetSum _ (fun a _ => integrable_finsetSum _ (fun b _ => hgi a b))]
  simp_rw [integral_finsetSum _ (fun b _ => hgi _ b)]
  unfold circleCharge
  rw [← Equiv.sum_comp e (fun a => ∑ b, ∫ x, g a b x)]
  apply sum_congr rfl
  intro a _
  rw [← Equiv.sum_comp f (fun b => ∫ x, g (e a) b x)]
  apply sum_congr rfl
  intro b _
  unfold g
  simp only [hEquiv a b]
  split_ifs
  · have hpair : pairTest (N := N) (M := M) R ⟨i,e a⟩ ⟨j,f b⟩ =
        (direction u) ⁻¹' circlePair N M (R i).q (R j).q k l a b := by
      ext x
      simp only [pairTest, active, circlePair, Set.mem_preimage, Set.mem_ofPred_eq,
        phase_of_scalar hk, phase_of_scalar hl, atomOffset, e, f, unitMultiply, Equiv.coe_fn_mk,
        hv, hw]
    rw [integral_indicator (pairTest_measurable R _ _), setIntegral_const, smul_eq_mul, hpair,
      (primitive_direction_uniform hu).measureReal_preimage
        (circlePair_measurable N M _ _ k l a b).nullMeasurableSet]
    rfl
  · exact integral_zero _ _

/-- A normalized residue lift shifts the primitive argument by a grid point
    of the common period, with the same sign as the row's scalar factor. -/
lemma scalar_residue_shift [NeZero M] [NeZero q] (hd : q ∣ M) (k : ℤ)
    (z : ZMod M) (t : UnitAddCircle) :
    (((M / q : ℕ) : ℤ) * k) • (t + ZMod.toAddCircle z) =
      (((M / q : ℕ) : ℤ) * k) • t +
        ZMod.toAddCircle ((k : ZMod q) * ZMod.castHom hd (ZMod q) z) := by
  rw [smul_add]
  congr 1
  rw [mul_comm, mul_smul, natCast_zsmul, toAddCircle_castHom hd, ← map_zsmul]
  rw [zsmul_eq_mul]

def shiftedCirclePair (N : ℕ) (c d : ℤ) (v : UnitAddCircle) : Set UnitAddCircle :=
  {t | c • t ∈ Model.block N ∧ d • (t + v) ∈ Model.block N}

lemma circlePair_measure_by_difference {N : ℕ} [NeZero M] [NeZero q] [NeZero r]
    (hq : q ∣ M) (hr : r ∣ M) (k l : ℤ) (a b : ZMod M) :
    volume.real (circlePair N M q r k l (ZMod.castHom hq (ZMod q) a)
      (ZMod.castHom hr (ZMod r) b)) =
    volume.real (shiftedCirclePair N (((M / q : ℕ) : ℤ) * k) (((M / r : ℕ) : ℤ) * l)
      (ZMod.toAddCircle (b - a))) := by
  let c := ((M / q : ℕ) : ℤ) * k
  let d := ((M / r : ℕ) : ℤ) * l
  have hset : circlePair N M q r k l (ZMod.castHom hq (ZMod q) a)
      (ZMod.castHom hr (ZMod r) b) =
    (fun t : UnitAddCircle => t + ZMod.toAddCircle a) ⁻¹'
      shiftedCirclePair N c d (ZMod.toAddCircle (b - a)) := by
    ext t
    simp only [circlePair, shiftedCirclePair, Set.mem_preimage, Set.mem_ofPred_eq, c, d,
      scalar_residue_shift hq, map_sub]
    rw [show t + ZMod.toAddCircle a + (ZMod.toAddCircle b - ZMod.toAddCircle a) =
      t + ZMod.toAddCircle b by abel, scalar_residue_shift hr]
  have hc : Continuous (fun t : UnitAddCircle => c • t) := by fun_prop
  have hd : Continuous (fun t : UnitAddCircle => d • (t + ZMod.toAddCircle (b - a))) := by
    fun_prop
  have hm : MeasurableSet (shiftedCirclePair N c d (ZMod.toAddCircle (b - a))) :=
    ((block_measurable N).preimage hc.measurable).inter
      ((block_measurable N).preimage hd.measurable)
  rw [hset, (measurePreserving_add_right volume (ZMod.toAddCircle a)).measureReal_preimage
    hm.nullMeasurableSet]

lemma circleCharge_difference_average {N : ℕ} [NeZero M] [NeZero q] [NeZero r]
    (hq : q ∣ M) (hr : r ∣ M) (k l : ℤ) :
    circleCharge N M q r k l =
      (∑ z : ZMod M, if ZMod.castHom ((Nat.gcd_dvd_left q r).trans hq) (ZMod (q.gcd r)) z ≠ 0
        then volume.real (shiftedCirclePair N (((M / q : ℕ) : ℤ) * k)
          (((M / r : ℕ) : ℤ) * l) (ZMod.toAddCircle z)) else 0) / M := by
  let c := ((M / q : ℕ) : ℤ) * k
  let d := ((M / r : ℕ) : ℤ) * l
  let hG : q.gcd r ∣ M := (Nat.gcd_dvd_left q r).trans hq
  let castG := ZMod.castHom hG (ZMod (q.gcd r))
  let φ : ZMod M × ZMod M →+ ZMod q × ZMod r :=
    ((ZMod.castHom hq (ZMod q)).toAddMonoidHom.comp (AddMonoidHom.fst _ _)).prod
      ((ZMod.castHom hr (ZMod r)).toAddMonoidHom.comp (AddMonoidHom.snd _ _))
  let Δ : ZMod M × ZMod M →+ ZMod M := AddMonoidHom.snd _ _ - AddMonoidHom.fst _ _
  have hφ : Function.Surjective φ := by
    rintro ⟨a,b⟩
    obtain ⟨x,hx⟩ := ZMod.castHom_surjective hq a
    obtain ⟨y,hy⟩ := ZMod.castHom_surjective hr b
    exact ⟨⟨x,y⟩, Prod.ext hx hy⟩
  have hΔ : Function.Surjective Δ := fun z => ⟨⟨0, z⟩, by simp [Δ]⟩
  let f (p : ZMod q × ZMod r) :=
    if differenceResidue q r p ≠ 0 then volume.real (circlePair N M q r k l p.1 p.2) else 0
  let g (z : ZMod M) :=
    if castG z ≠ 0 then volume.real (shiftedCirclePair N c d (ZMod.toAddCircle z)) else 0
  have hfg (p : ZMod M × ZMod M) : f (φ p) = g (Δ p) := by
    rcases p with ⟨a,b⟩
    have he : differenceResidue q r (φ (a,b)) = -(castG (b-a)) := by
      change (ZMod.castHom (Nat.gcd_dvd_left q r) (ZMod (q.gcd r)))
        (ZMod.castHom hq (ZMod q) a) - (ZMod.castHom (Nat.gcd_dvd_right q r) (ZMod (q.gcd r)))
        (ZMod.castHom hr (ZMod r) b) = _
      rw [← RingHom.comp_apply, ← RingHom.comp_apply, ZMod.castHom_comp (Nat.gcd_dvd_left q r) hq,
        ZMod.castHom_comp (Nat.gcd_dvd_right q r) hr, map_sub, neg_sub]
    change (if differenceResidue q r (φ (a,b)) ≠ 0 then
      volume.real (circlePair N M q r k l (ZMod.castHom hq _ a)
        (ZMod.castHom hr _ b)) else 0) = g (b-a)
    simp only [he, neg_ne_zero, circlePair_measure_by_difference hq hr, g, c, d]
  have hc : circleCharge N M q r k l = (∑ p : ZMod q × ZMod r, f p) /
      Fintype.card (ZMod q × ZMod r) := by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Fintype.sum_prod_type f]
    simp only [circleCharge, div_eq_mul_inv, Nat.cast_mul, mul_inv]
    simp_rw [sum_mul]
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro b _
    by_cases h : differenceResidue q r (a,b) = 0 <;> simp [f, h, mul_comm, mul_assoc]
  rw [hc, ← sum_readout_average φ hφ f]
  simp_rw [hfg]
  rw [sum_readout_average Δ hΔ g, ZMod.card]

end
end Height.Work8
