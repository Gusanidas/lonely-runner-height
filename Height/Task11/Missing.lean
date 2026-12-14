module

public import Height.Task11.Comparison

@[expose] public section

/-! Compare the original avoidance event after including every missing speed
with a short representation at the current denominator. -/
namespace Height.Work11

open MeasureTheory Finset Removal
open scoped Classical
noncomputable section

def Representable {n : ℕ} {V : Speeds} (s : State n V) (h v : ℕ) : Prop :=
  ∃ (q : ℕ) (a : Vec s.d), 1 ≤ q ∧ q ≤ n^25 ∧ size a ≤ 2^h*n^25 ∧
    (q:ℤ) * ((s.L*v:ℕ):ℤ) = dot a s.b

def candidates {n : ℕ} {V : Speeds} (s : State n V) (h : ℕ) : Speeds :=
  (V \ s.B).filter (Representable s h)

def timeBlock (n v : ℕ) : Set UnitAddCircle :=
  {t | ‖v • t‖ ≤ 1/((n:ℝ)+1)}

def joinedTime {n : ℕ} {V : Speeds} (s : State n V) (B : Speeds) : Set UnitAddCircle :=
  (orbit s.b ⁻¹' s.event) ∩ ⋂ i : ↥B, (timeBlock n (s.L*i.val))ᶜ

lemma joined_meas {n : ℕ} {V : Speeds} (s : State n V) (B : Speeds) :
    MeasurableSet (joinedTime s B) :=
  ((event_meas s).preimage (Work2.orbit_cont _).measurable).inter
    (MeasurableSet.iInter fun _ => (Work2.blocker_meas _ _).compl)

lemma candidate_subset {n : ℕ} {V : Speeds} (s : State n V) (h : ℕ) :
    candidates s h ⊆ V \ s.B := filter_subset _ _

lemma representable_rows {n h : ℕ} {V : Speeds} (s : State n V) (hv : Valid (n+1) V) :
    ∃ (R : Fin (candidates s h).card → Row s.d),
      ∀ i, (R i).q ≤ n^25 ∧ size (R i).a ≤ 2^h*n^25 ∧ (R i).ends.card ≤ 2 ∧
        ((R i).q:ℤ) * ((s.L:ℤ) * (((speedIndex (candidates s h)) i).val:ℤ)) =
          dot (R i).a s.b ∧ (R i).forbid = Model.block (n+1) := by
  let e := speedIndex (candidates s h)
  have hex (i : Fin (candidates s h).card) :=
    (mem_filter.mp (e i).property).2
  choose q a hq hq' ha he using hex
  have hnz (i : Fin (candidates s h).card) : a i ≠ 0 := by
    intro hz
    have hp : (0:ℤ) < (q i:ℤ) * ((s.L*(e i).val:ℕ):ℤ) := by
      exact_mod_cast Nat.mul_pos (hq i) (Nat.mul_pos s.pos
        (hv.1 _ (mem_sdiff.mp (candidate_subset s h (e i).property)).1))
    rw [he i,hz] at hp
    simp [dot] at hp
  refine ⟨fun i => Work7.speedRow (n+1) (a i) (q i) (hnz i) (hq i), fun i =>
    ⟨hq' i, ha i, Work7.speedRow_ends_card _ _ _ _ _, ?_, rfl⟩⟩
  simpa only [Work7.speedRow_q, Work7.speedRow_a, e, Nat.cast_mul] using he i

lemma joint_cost {n h m : ℕ} {V : Speeds} (s : State n V) (R : Fin m → Row s.d)
    (hm : m ≤ n) (hc : s.cost ≤ 2^h)
    (ha : ∀ i, size (R i).a ≤ 2^h*n^25) (he : ∀ i, (R i).ends.card ≤ 2) :
    cost (Fin.append (integralRows s) R) ≤ 2^h*(1+2*n^26) := by
  have htotal : (∑ i, (R i).ends.card * size (R i).a) ≤ n*(2*(2^h*n^25)) := calc
    _ ≤ ∑ _i : Fin m, 2*(2^h*n^25) := sum_le_sum fun i _ => Nat.mul_le_mul (he i) (ha i)
    _ = m*(2*(2^h*n^25)) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hm
  unfold cost
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rw [← add_assoc]
  change cost (integralRows s) + _ ≤ _
  calc
    _ ≤ 2^h+n*(2*(2^h*n^25)) := Nat.add_le_add ((integralRows_cost s).trans hc) htotal
    _ = _ := by rw [pow_succ n 25]; ring

lemma actual_joint {n M : ℕ} {V B : Speeds} (s : State n V)
    (R : Fin B.card → Row s.d) (hq : ∀ i, (R i).q ∣ M ∧
      ((R i).q:ℤ) * ((s.L:ℤ) * (((speedIndex B) i).val:ℤ)) = dot (R i).a s.b ∧
      (R i).forbid = Model.block (n+1)) :
    actualSet s.b M (Fin.append (integralRows s) R) =
      (fun t : UnitAddCircle => M • t) ⁻¹' joinedTime s B := by
  unfold actualSet joinedTime
  rw [formal_append, formal_integral _ (integralRows_q s), event_rows]
  ext t
  simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_iInter, ← orbit_dilate]
  apply and_congr_right
  intro _
  have hphase (i : Fin B.card) :=
    row_orbit (b := s.b) (r := R i) (L := s.L) (v := (speedIndex B i).val)
      rfl (hq i).1 (by simpa only [Nat.cast_mul] using (hq i).2.1) t
  change (∀ i, phase M (R i) (orbit s.b t) ∉ (R i).forbid) ↔
    ∀ i : ↥B, M • t ∈ (timeBlock n (s.L*i.val))ᶜ
  simp only [hphase, fun i => (hq i).2.2, Model.block, timeBlock,
    Set.mem_ofPred_eq, Set.mem_compl_iff, Nat.cast_add, Nat.cast_one]
  exact ((speedIndex B).surjective.forall
    (p := fun i => ¬ ‖(s.L*i.val) • (M • t)‖ ≤ 1/((n:ℝ)+1))).symm

lemma joined_time_bound {n X h k : ℕ} {V : Speeds} (s : State n V)
    (hr : Room n X s.d) (hV : Valid (n+1) V) (hc : WeakCover (n+1) V)
    (hk : k ≤ n) (hd : s.deficit ≤ k) (hcost : s.cost ≤ 2^h) (hf : s.clean X h) :
    volume.real (joinedTime s (candidates s h)) ≤
      2*fraction n k*s.actual + 3/(n:ℝ)^11 := by
  let B := candidates s h
  let missingBad := (V \ s.B) \ B
  let E := orbit s.b ⁻¹' s.event
  let part (v : ℕ) := E ∩ timeBlock n (s.L*v)
  have hm : missingBad.card ≤ k := (card_le_card sdiff_subset).trans hd
  have hsubset : joinedTime s B ⊆ ⋃ v ∈ missingBad, part v := by
    intro t ht
    obtain ⟨v, hv, hb⟩ := hc (s.L • t)
    have hblock : t ∈ timeBlock n (s.L*v) := by
      change ‖(s.L*v) • t‖ ≤ 1/((n:ℝ)+1)
      simpa only [Nat.cast_add, Nat.cast_one, Nat.mul_comm s.L v, mul_smul] using hb
    have hvB : v ∉ s.B := by
      intro hvB
      have htB := ht.1.1 (⟨v,hvB⟩ : ↥s.B)
      have hh : direction (s.a ⟨v,hvB⟩) (orbit s.b t) = (s.L*v) • t := by
        unfold direction
        rw [Work2.pairing, ← s.eqn ⟨v,hvB⟩]
        simp only [← Int.natCast_mul, natCast_zsmul]
      rw [hh] at htB
      exact htB (by simpa [timeBlock, Model.block] using hblock)
    have hvR : v ∉ B := by
      intro hvR
      exact (Set.mem_iInter.mp ht.2 ⟨v,hvR⟩) hblock
    exact Set.mem_iUnion₂.mpr ⟨v, mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hv,hvB⟩,hvR⟩, ht.1,hblock⟩
  have hone (v : ℕ) (hv : v ∈ missingBad) :
      volume.real (part v) ≤ (2/((n:ℝ)+1))*s.actual + 3/(n:ℝ)^12 := by
    have hvm := (mem_sdiff.mp hv).1
    have hvV := (mem_sdiff.mp hvm).1
    have hsep (a : ℕ) (c : Vec s.d) (ha : 1 ≤ a) (ha' : a ≤ n^25) (he : size c ≤ 2^h*n^25) :
        (a:ℤ) * ((s.L*v:ℕ):ℤ) ≠ dot c s.b := by
      intro eq
      exact (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨hvm, a,c,ha,ha',he,eq⟩)
    have hs := Height.single s.b (integralRows s) (s.L*v) s.dimPos hr.square
      (Nat.mul_pos s.pos (hV.1 _ hvV)) (integralRows_q s)
      ((integralRows_cost s).trans hcost) (clean_single s hr hf) hsep
    simpa only [actualSet, event_rows, part, E, timeBlock, State.actual] using hs
  have hn : (0:ℝ) < n := by exact_mod_cast room_n_pos hr
  have hkR : (k:ℝ) ≤ n := by exact_mod_cast hk
  have hmR : (missingBad.card:ℝ) ≤ k := by exact_mod_cast hm
  have hnon : 0 ≤ (2/((n:ℝ)+1))*s.actual + 3/(n:ℝ)^12 := by
    have : 0 ≤ s.actual := measureReal_nonneg
    positivity
  calc
    _ ≤ volume.real (⋃ v ∈ missingBad, part v) := measureReal_mono hsubset (measure_ne_top volume _)
    _ ≤ ∑ v ∈ missingBad, volume.real (part v) := measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _v ∈ missingBad, ((2/((n:ℝ)+1))*s.actual + 3/(n:ℝ)^12) := sum_le_sum hone
    _ ≤ (k:ℝ)*((2/((n:ℝ)+1))*s.actual + 3/(n:ℝ)^12) := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hmR hnon
    _ ≤ _ := by
      unfold fraction
      have h := mul_le_mul_of_nonneg_right hkR (show 0 ≤ 3/(n:ℝ)^12 by positivity)
      rw [show (n:ℝ)*(3/(n:ℝ)^12) = 3/(n:ℝ)^11 by field_simp] at h
      linarith only [h, show k*((2/((n:ℝ)+1))*s.actual + 3/(n:ℝ)^12) =
        2*(k/((n:ℝ)+1))*s.actual + k*(3/(n:ℝ)^12) by ring]

lemma joint_formal_bound {n X h k M : ℕ} {V : Speeds} (s : State n V)
    (R : Fin (candidates s h).card → Row s.d)
    (hr : Room n X s.d) (hV : Valid (n+1) V) (hc : WeakCover (n+1) V)
    (hk : k ≤ n) (hd : s.deficit ≤ k) (hcost : s.cost ≤ 2^h) (hf : s.clean X h)
    (hM : 0 < M)
    (hR : ∀ i, (R i).q ∣ M ∧ (R i).q ≤ n^25 ∧ size (R i).a ≤ 2^h*n^25 ∧
      (R i).ends.card ≤ 2 ∧ ((R i).q:ℤ) * ((s.L:ℤ) *
        (((speedIndex (candidates s h)) i).val:ℤ)) = dot (R i).a s.b ∧
      (R i).forbid = Model.block (n+1)) :
    volume.real (formalSet M (Fin.append (integralRows s) R)) ≤
      2*fraction n k*s.actual + 2/(n:ℝ)^10 := by
  have hm := (card_le_card (candidate_subset s h)).trans (hd.trans hk)
  have hcost' := joint_cost s R hm hcost (fun i => (hR i).2.2.1) (fun i => (hR i).2.2.2.1)
  have hcomp := (abs_sub_le_iff.mp (joint_close s R hr hM hm hf
    (fun i => ⟨(hR i).1,(hR i).2.1⟩) hcost')).2
  rw [actual_joint s R (fun i => ⟨(hR i).1, (hR i).2.2.2.2⟩),
    (time_dilation M hM).measureReal_preimage (joined_meas s _).nullMeasurableSet] at hcomp
  have hb := joined_time_bound s hr hV hc hk hd hcost hf
  have hn : (2:ℝ) ≤ n := by exact_mod_cast ((by decide : 2 ≤ 2^32).trans hr.large)
  have hn' : (0:ℝ) < n := by linarith
  have herr : 3/(n:ℝ)^11 + 1/(n:ℝ)^12 ≤ 2/(n:ℝ)^10 := by
    field_simp
    nlinarith
  linarith only [hcomp,hb,herr]

end
end Height.Work11
