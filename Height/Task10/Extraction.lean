module

public import Height.Round3
public import Height.Task10.Geometry
public import Height.Task7.Rows

@[expose] public section

/-! Group the ordinary arcs and the auxiliary masks, paying once for their
width. An ordinary class that succeeds can be represented by its speeds. -/
namespace Height.Work10

open Finset MeasureTheory Removal Work8
open scoped Classical Height.Work2
noncomputable section

set_option maxRecDepth 4096

private def circleUnion {ι : Type*} (I : Finset ι) (c : ι → ℤ) (F : ι → Set Circle) :
    Set Circle :=
  ⋃ i ∈ I, (fun y : Circle => c i • y) ⁻¹' F i

private lemma mem_circleUnion {ι : Type*} {I : Finset ι} {c : ι → ℤ} {F : ι → Set Circle}
    {x : Circle} : x ∈ circleUnion I c F ↔ ∃ i ∈ I, c i • x ∈ F i := by
  simp [circleUnion]

private lemma circleUnion_measurable {ι : Type*} (I : Finset ι) (c : ι → ℤ)
    {F : ι → Set Circle} (hF : ∀ i, MeasurableSet (F i)) :
    MeasurableSet (circleUnion I c F) :=
  I.measurableSet_biUnion fun i _ => (hF i).preimage (continuous_zsmul (c i)).measurable

private lemma circleUnion_width {ι : Type*} (I : Finset ι) {c : ι → ℤ}
    (hc : ∀ i, c i ≠ 0) {F : ι → Set Circle} (hF : ∀ i, MeasurableSet (F i)) :
    volume.real (circleUnion I c F) ≤ ∑ i ∈ I, volume.real (F i) := by
  apply (measureReal_biUnion_finset_le I _).trans_eq
  exact sum_congr rfl fun i _ =>
    (Measure.measurePreserving_zsmul volume (hc i)).measureReal_preimage
      (hF i).nullMeasurableSet

private def circleUnionEnds {ι : Type*} (I : Finset ι) {c : ι → ℤ} (hc : ∀ i, c i ≠ 0)
    (E : ι → Finset Circle) : Finset Circle :=
  I.biUnion fun i => pullEnds (c i) (hc i) (E i)

private lemma circleUnion_frontier {ι : Type*} (I : Finset ι) {c : ι → ℤ} (hc : ∀ i, c i ≠ 0)
    {F : ι → Set Circle} {E : ι → Finset Circle}
    (hF : ∀ i, frontier (F i) ⊆ (E i : Set Circle)) :
    frontier (circleUnion I c F) ⊆ (circleUnionEnds I hc E : Set Circle) := by
  intro x hx
  obtain ⟨i, hi, hix⟩ := Set.mem_iUnion₂.mp (I.frontier_biUnion_subset _ hx)
  exact mem_biUnion.mpr ⟨i, hi, pullEnds_frontier (hc i) (hF i) hix⟩

private lemma proportional_height {S : Speeds} (hS : S.Nonempty) (hpos : Positive S)
    {L K : ℕ} (hL : 0 < L) {w : ℤ}
    (c : ↥S → ℤ) (he : ∀ i : ↥S, (L : ℤ) * (i.val : ℤ) = c i * w)
    (hc : ∀ i, (c i).natAbs ≤ K) : height S ≤ K := by
  have habs (i : ↥S) : L * i.val = (c i).natAbs * w.natAbs := by
    simpa [Int.natAbs_mul] using congrArg Int.natAbs (he i)
  have hdiv : w.natAbs ∣ L * divisor S := by
    have heq : (S.gcd fun v => L * v) = L * divisor S := by
      simpa [divisor] using (Finset.gcd_mul_left (s := S) (f := id) (a := L))
    rw [← heq]
    exact dvd_gcd fun v hv => ⟨(c ⟨v, hv⟩).natAbs, (habs ⟨v, hv⟩).trans (mul_comm _ _)⟩
  obtain ⟨i, hi, hs⟩ := exists_mem_eq_sup S hS id
  have htop : L * topSpeed S ≤ w.natAbs * K := by
    rw [topSpeed, hs]
    calc
      _ = w.natAbs * (c ⟨i, hi⟩).natAbs := (habs ⟨i, hi⟩).trans (mul_comm _ _)
      _ ≤ _ := Nat.mul_le_mul_left _ (hc _)
  have hdp : 0 < divisor S :=
    Nat.pos_of_ne_zero (gcd_ne_zero_iff.mpr ⟨i, hi, (hpos i hi).ne'⟩)
  have hbound : topSpeed S ≤ divisor S * K :=
    Nat.le_of_mul_le_mul_left (htop.trans (by
      rw [← mul_assoc]
      exact Nat.mul_le_mul_right _ (Nat.le_of_dvd (Nat.mul_pos hL hdp) hdiv))) hL
  rw [height, div_le_iff₀ (by exact_mod_cast hdp)]
  exact_mod_cast hbound.trans_eq (mul_comm _ _)

private lemma class_found {n h : ℕ} {V : Speeds} (s : State n V) (hV : Positive V)
    (hcost : s.cost ≤ 2^h) (I : Finset ↥s.B) (a : Vec s.d) (ha : primitive a)
    (c : ↥s.B → ℤ) (hc : ∀ i ∈ I, ∀ k, s.a i k = c i * a k)
    (hsmall : volume.real (circleUnion I c (fun _ => Model.block (n+1)))ᶜ ≤ theta) :
    Found n V h := by
  classical
  let S : Speeds := I.image Subtype.val
  have hmem (i : ℕ) : i ∈ S ↔ ∃ j ∈ I, (j : ℕ) = i := mem_image
  have hsub : S ⊆ V := by
    intro i hi
    obtain ⟨j, _, rfl⟩ := (hmem i).mp hi
    exact s.sub j.property
  have hI : I.Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn] at hsmall
    simp [circleUnion, theta] at hsmall
    norm_num at hsmall
  have hS : S.Nonempty := hI.image _
  let lift (i : ↥S) : ↥s.B := ⟨i, by
    obtain ⟨j, _, he⟩ := (hmem i).mp i.property
    exact he ▸ j.property⟩
  have hlift (i : ↥S) : lift i ∈ I := by
    obtain ⟨j, hj, he⟩ := (hmem i).mp i.property
    exact (Subtype.ext (show (j : ℕ) = (lift i : ℕ) from he)) ▸ hj
  let w := dot a s.b
  have he (i : ↥s.B) (hi : i ∈ I) : (s.L : ℤ) * (i.val : ℤ) = c i * w := by
    rw [s.eqn i]
    change dot (s.a i) s.b = c i * dot a s.b
    rw [dot, dot, mul_sum]
    apply sum_congr rfl
    intro j _
    rw [hc i hi j, mul_assoc]
  have hlhs (i : ↥s.B) : 0 < (s.L : ℤ) * (i.val : ℤ) :=
    mul_pos (by exact_mod_cast s.pos) (by exact_mod_cast hV i (s.sub i.property))
  have hw : w ≠ 0 := by
    obtain ⟨i, hi⟩ := hI
    intro hz
    have hp := hlhs i
    rw [he i hi, hz, mul_zero] at hp
    exact (lt_irrefl 0) hp
  have hbound (i : ↥s.B) (hi : i ∈ I) : (c i).natAbs ≤ 2^h := by
    have hsize : (c i).natAbs ≤ size (s.a i) := by
      rw [size_scale (hc i hi)]
      exact Nat.le_mul_of_pos_right _ (primitive_size_pos ha)
    have hsum := single_le_sum (f := fun i : ↥s.B => 2 * size (s.a i))
      (fun _ _ => Nat.zero_le _) (mem_univ i)
    exact (hsize.trans (by unfold State.cost; omega)).trans hcost
  refine ⟨S, hsub, ?_, ?_⟩
  · let A : Set Circle := (circleUnion I c (fun _ => Model.block (n+1)))ᶜ
    let B : Set Circle := {t | ∀ v ∈ S, 1 / ((n+1 : ℕ) : ℝ) < ‖v • t‖}
    have hA : MeasurableSet A := (circleUnion_measurable I c (fun _ => block_measurable _)).compl
    have hB : MeasurableSet B := by
      have hEq : B = ⋂ i : ↥S, {t : Circle | 1 / ((n+1 : ℕ) : ℝ) < ‖i.val • t‖} := by
        ext t
        simp [B]
      rw [hEq]
      exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const
        (continuous_norm.comp (continuous_nsmul i.val)).measurable
    have hscalar (i : ↥s.B) (hi : i ∈ I) (t : Circle) :
        i.val • ((s.L : ℤ) • t) = c i • (w • t) := by
      rw [← natCast_zsmul, ← mul_smul, mul_comm (i.val : ℤ), he i hi, mul_smul]
    have hset : (fun t : Circle => (s.L : ℤ) • t) ⁻¹' B = (fun t : Circle => w • t) ⁻¹' A := by
      ext t
      change (∀ v ∈ S, 1 / ((n+1 : ℕ) : ℝ) < ‖v • ((s.L : ℤ) • t)‖) ↔
        ¬ w • t ∈ circleUnion I c (fun _ => Model.block (n+1))
      simp only [mem_circleUnion, Model.block, Set.mem_ofPred_eq, not_exists, not_and, not_le]
      exact ⟨fun H i hi => by rw [← hscalar i hi]; exact H i ((hmem i).mpr ⟨i, hi, rfl⟩),
        fun H v hv => by obtain ⟨i, hi, rfl⟩ := (hmem v).mp hv; rw [hscalar i hi]; exact H i hi⟩
    have hL : (s.L : ℤ) ≠ 0 := by exact_mod_cast s.pos.ne'
    change volume.real B ≤ theta
    rw [← (Measure.measurePreserving_zsmul volume hL).measureReal_preimage hB.nullMeasurableSet,
      hset, (Measure.measurePreserving_zsmul volume hw).measureReal_preimage hA.nullMeasurableSet]
    exact hsmall
  · exact_mod_cast proportional_height hS (fun i hi => hV i (hsub hi)) s.pos
      (fun i => c (lift i)) (fun i => he (lift i) (hlift i)) (fun i => hbound (lift i) (hlift i))

theorem extraction_of_strips (strips : StripGoal) : ExtractionGoal := by
  intro n h V s z hn hV hcost hz haux htotal
  let R : (↥s.B ⊕ Fin s.aux.m) → Row s.d :=
    Sum.elim (fun i => Work7.speedRow (n+1) (s.a i) 1 (s.nz i) (by decide)) s.aux.rows
  let G := grouping (fun i => (R i).a) (fun i => (R i).nz)
  let I (j : Fin G.count) : Finset ↥s.B := univ.filter fun i => G.group (.inl i) = j
  let J (j : Fin G.count) : Finset (Fin s.aux.m) := univ.filter fun i => G.group (.inr i) = j
  let C := fun i : ↥s.B => G.coeff (.inl i)
  let D := fun i : Fin s.aux.m => G.coeff (.inr i)
  let O (j : Fin G.count) := circleUnion (I j) C (fun _ => Model.block (n+1))
  let A (j : Fin G.count) := circleUnion (J j) D (fun i => (s.aux.rows i).forbid)
  let F j := O j ∪ A j
  have hO j : MeasurableSet (O j) := circleUnion_measurable _ _ (fun _ => block_measurable _)
  have hA j : MeasurableSet (A j) := circleUnion_measurable _ _ (fun i => (s.aux.rows i).measurable)
  by_cases hgood : ∃ j, volume.real (O j)ᶜ ≤ theta
  · obtain ⟨j, hj⟩ := hgood
    refine Or.inl (class_found s hV.1 hcost (I j) (G.rep j) (G.prim j) C ?_ hj)
    intro i hi k
    have he : G.group (.inl i) = j := (mem_filter.mp hi).2
    simpa only [R, Sum.elim_inl, Work7.speedRow_a, he] using G.scale (.inl i) k
  push Not at hgood
  let P (j : Fin G.count) : Row s.d := {
    a := G.rep j
    nz := primitive_ne_zero (G.prim j)
    q := 1
    pos := by decide
    forbid := F j
    measurable := (hO j).union (hA j)
    ends := circleUnionEnds (I j) (fun i => G.coeff_ne (.inl i)) (fun _ => Work7.endpoints (n+1)) ∪
      circleUnionEnds (J j) (fun i => G.coeff_ne (.inr i)) (fun i => (s.aux.rows i).ends)
    boundary := by
      intro x hx
      rcases frontier_union_subset _ _ hx with hx | hx
      · exact mem_union_left _ (circleUnion_frontier _ _ (fun _ => Work7.frontier_block) hx.1)
      · exact mem_union_right _ (circleUnion_frontier _ _ (fun i => (s.aux.rows i).boundary) hx.2) }
  have ho j : volume.real (O j) ≤ ∑ i ∈ I j, 2 / ((n+1 : ℕ) : ℝ) := by
    simpa only [block_width (by omega : 4 ≤ n+1)] using
      (circleUnion_width (I j) (fun i => G.coeff_ne (.inl i)) (fun _ => block_measurable (n+1)))
  have hau j : volume.real (A j) ≤ ∑ i ∈ J j, volume.real (s.aux.rows i).forbid :=
    circleUnion_width _ (fun i => G.coeff_ne (.inr i)) (fun i => (s.aux.rows i).measurable)
  have hmax j : volume.real (P j).forbid ≤ 1-z := by
    have hO' := measureReal_add_measureReal_compl (μ := (volume : Measure Circle)) (hO j)
    rw [probReal_univ] at hO'
    have hwidth : volume.real (A j) ≤ s.aux.width := by
      apply (hau j).trans
      unfold Masks.width
      exact sum_le_sum_of_subset_of_nonneg (subset_univ (J j)) (fun _ _ _ => measureReal_nonneg)
    have h := measureReal_union_le (μ := (volume : Measure Circle)) (O j) (A j)
    change volume.real (O j ∪ A j) ≤ _
    linarith [hgood j]
  have ht : (∑ j, volume.real (P j).forbid) ≤ 2*(1-z) := by
    calc
      _ ≤ ∑ j, ((∑ i ∈ I j, 2 / ((n+1 : ℕ) : ℝ)) +
          ∑ i ∈ J j, volume.real (s.aux.rows i).forbid) := by
        exact sum_le_sum fun j _ =>
          (measureReal_union_le (O j) (A j)).trans (add_le_add (ho j) (hau j))
      _ = 2 * (s.B.card : ℝ) / ((n:ℝ)+1) + s.aux.width := by
        rw [sum_add_distrib]
        rw [show (∑ j, ∑ i ∈ I j, 2 / ((n+1 : ℕ) : ℝ)) = ∑ _i : ↥s.B, 2 / ((n+1 : ℕ) : ℝ)
          from sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _]
        rw [show (∑ j, ∑ i ∈ J j, volume.real (s.aux.rows i).forbid) = s.aux.width
          from sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _]
        simp [mul_comm (2 : ℝ), mul_div_assoc]
      _ ≤ _ := htotal
  have hphase (i : ↥s.B ⊕ Fin s.aux.m) (x : Torus s.d) :
      direction (R i).a x = G.coeff i • direction (G.rep (G.group i)) x :=
    direction_scale (G.scale i) x
  have hphaseO (i : ↥s.B) (x : Torus s.d) :
      C i • phase 1 (P (G.group (.inl i))) x = direction (s.a i) x := by
    rw [phase_integral (r := P _) rfl, one_smul]
    exact (hphase (.inl i) x).symm
  have hphaseA (i : Fin s.aux.m) (x : Torus s.d) :
      D i • phase 1 (P (G.group (.inr i))) x = phase 1 (s.aux.rows i) x := by
    rw [phase_integral (r := P _) rfl, phase_integral (s.aux.integral i), one_smul]
    exact (hphase (.inr i) x).symm
  have hset : formalSet 1 P = s.event := by
    ext x
    change (∀ j, phase 1 (P j) x ∉ F j) ↔
      (∀ i, direction (s.a i) x ∉ Model.block (n+1)) ∧
        (∀ i, phase 1 (s.aux.rows i) x ∉ (s.aux.rows i).forbid)
    constructor
    · intro H
      constructor
      · intro i hi
        apply H (G.group (.inl i))
        apply Or.inl
        exact mem_circleUnion.mpr ⟨i, by simp [I], by rwa [hphaseO]⟩
      · intro i hi
        apply H (G.group (.inr i))
        apply Or.inr
        exact mem_circleUnion.mpr ⟨i, by simp [J], by rwa [hphaseA]⟩
    · rintro ⟨H, K⟩ j (ho | ha)
      · obtain ⟨i, hi, hii⟩ := mem_circleUnion.mp ho
        have he := (mem_filter.mp hi).2
        rw [← he, hphaseO] at hii
        exact H i hii
      · obtain ⟨i, hi, hii⟩ := mem_circleUnion.mp ha
        have he := (mem_filter.mp hi).2
        rw [← he, hphaseA] at hii
        exact K i hii
  apply Or.inr
  change z^2 ≤ volume.real s.event
  rw [← hset]
  exact strips P z (fun _ => rfl) G.transv hz hmax ht

end
end Height.Work10
