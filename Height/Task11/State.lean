module

public import Height.Task11.Missing

@[expose] public section

/-! The next integral system keeps the generator vector and assigns each new
integral row its original speed label. -/
namespace Height.Work11

open MeasureTheory Finset Removal
open scoped Classical
noncomputable section

def gainDirection {n : ℕ} {V : Speeds} (s : State n V) (D : ℕ)
    {F : Speeds} (a : ↥F → Vec s.d) (v : ℕ) : Vec s.d :=
  if hv : v ∈ s.B then (D:ℤ) • s.a ⟨v,hv⟩
  else if hv : v ∈ F then a ⟨v,hv⟩ else 0

lemma gainDirection_old {n : ℕ} {V : Speeds} (s : State n V) (D : ℕ)
    {F : Speeds} (a : ↥F → Vec s.d) (i : ↥s.B) :
    gainDirection s D a i = (D:ℤ) • s.a i := by
  simp [gainDirection, i.property]

lemma gainDirection_new {n : ℕ} {V : Speeds} (s : State n V) (D : ℕ)
    {F : Speeds} (a : ↥F → Vec s.d) (hF : F ⊆ V \ s.B) (i : ↥F) :
    gainDirection s D a i = a i := by
  simp [gainDirection, (mem_sdiff.mp (hF i.property)).2, i.property]

def gainState {n : ℕ} {V : Speeds} (s : State n V) (D : ℕ) (hD : 0 < D)
    {F : Speeds} (a : ↥F → Vec s.d) (hF : F ⊆ V \ s.B)
    (ha : ∀ i, a i ≠ 0 ∧ ((D*s.L:ℕ):ℤ) * (i.val:ℤ) = dot (a i) s.b)
    (P : Masks s.d) : State n V where
  d := s.d
  dimPos := s.dimPos
  b := s.b
  L := D*s.L
  pos := Nat.mul_pos hD s.pos
  B := s.B ∪ F
  nonempty := s.nonempty.mono subset_union_left
  sub := union_subset s.sub (hF.trans sdiff_subset)
  a := fun i => gainDirection s D a i
  nz i := by
    rcases mem_union.mp i.property with ho | hn
    · rw [gainDirection_old s D a ⟨i,ho⟩]
      exact (scaleRow D hD (Work7.speedRow (n+1) (s.a ⟨i,ho⟩) 1
        (s.nz _) (by decide))).nz
    · rw [gainDirection_new s D a hF ⟨i,hn⟩]
      exact (ha ⟨i,hn⟩).1
  eqn i := by
    rcases mem_union.mp i.property with ho | hn
    · rw [gainDirection_old s D a ⟨i,ho⟩, dot_scale, ← s.eqn ⟨i,ho⟩]
      push_cast
      ring
    · rw [gainDirection_new s D a hF ⟨i,hn⟩]
      exact (ha ⟨i,hn⟩).2
  aux := updateMasks D hD s.aux P

lemma gain_cost {n : ℕ} {V : Speeds} (s : State n V) (D : ℕ) (hD : 0 < D)
    {F : Speeds} (a : ↥F → Vec s.d) (hF : F ⊆ V \ s.B)
    (ha : ∀ i, a i ≠ 0 ∧ ((D*s.L:ℕ):ℤ) * (i.val:ℤ) = dot (a i) s.b)
    (P : Masks s.d) :
    (gainState s D hD a hF ha P).cost ≤
      D*s.cost + (∑ i : ↥F, 2*size (a i)) + P.cost := by
  have hdis : Disjoint s.B F := Finset.disjoint_left.mpr fun v ho hf =>
    (mem_sdiff.mp (hF hf)).2 ho
  let f (v : ℕ) := 2 * size (gainDirection s D a v)
  have he (T : Speeds) : (∑ i : ↥T, f i.val) = ∑ v ∈ T, f v :=
    Finset.sum_coe_sort T f
  have hs : (∑ i : ↥(s.B ∪ F), f i.val) ≤
      D*(∑ i : ↥s.B, 2*size (s.a i)) + ∑ i : ↥F, 2*size (a i) := by
    rw [he, sum_union hdis, ← he s.B, ← he F]
    simp only [f, gainDirection_old, gainDirection_new s D a hF]
    rw [mul_sum]
    apply Nat.add_le_add_right
    apply sum_le_sum
    intro i _
    rw [mul_left_comm D]
    exact Nat.mul_le_mul_left _ (size_scale D (s.a i))
  have hm := updateMasks_cost D hD s.aux P
  change 1 + (∑ i : ↥(s.B ∪ F), f i.val) + (updateMasks D hD s.aux P).cost ≤ _
  unfold State.cost
  rw [Nat.mul_add, Nat.mul_add, mul_one]
  omega

lemma gain_event {n M : ℕ} {V : Speeds} (s : State n V) (D : ℕ) (hD : 0 < D)
    (hdiv : D ∣ M) {F : Speeds} (a : ↥F → Vec s.d) (hF : F ⊆ V \ s.B)
    (ha : ∀ i, a i ≠ 0 ∧ ((D*s.L:ℕ):ℤ) * (i.val:ℤ) = dot (a i) s.b)
    (P : Masks s.d) :
    (fun x : Torus s.d => (M/D) • x) ⁻¹' (gainState s D hD a hF ha P).event =
      ((fun x : Torus s.d => M • x) ⁻¹' s.event ∩
        (fun x : Torus s.d => (M/D) • x) ⁻¹' ordinary n a) ∩ formalSet (M/D) P.rows := by
  let T := gainState s D hD a hF ha P
  have hdilate (x : Torus s.d) : D • ((M/D) • x) = M • x := by
    rw [← mul_smul, Nat.mul_comm D, Nat.div_mul_cancel hdiv]
  have hspeed (x : Torus s.d) :
      (M/D) • x ∈ ordinary n T.a ↔ M • x ∈ ordinary n s.a ∧ (M/D) • x ∈ ordinary n a := by
    change (∀ i : ↥(s.B ∪ F),
      direction (gainDirection s D a i) ((M/D) • x) ∉ Model.block (n+1)) ↔ _
    constructor
    · intro h
      refine ⟨fun i => ?_, fun i => ?_⟩
      · have hi := h (⟨i,mem_union_left _ i.property⟩ : ↥(s.B ∪ F))
        rwa [gainDirection_old s D a i, direction_scale, ← direction_dilate, hdilate] at hi
      · have hi := h (⟨i,mem_union_right _ i.property⟩ : ↥(s.B ∪ F))
        rwa [gainDirection_new s D a hF i] at hi
    · rintro ⟨ho,hn⟩ i
      rcases mem_union.mp i.property with hi | hi
      · rw [gainDirection_old s D a ⟨i,hi⟩, direction_scale, ← direction_dilate, hdilate]
        exact ho ⟨i,hi⟩
      · rw [gainDirection_new s D a hF ⟨i,hi⟩]
        exact hn ⟨i,hi⟩
  have hmasks (x : Torus s.d) :
      (M/D) • x ∈ formalSet 1 T.aux.rows ↔
        M • x ∈ formalSet 1 s.aux.rows ∧ x ∈ formalSet (M/D) P.rows := by
    change (M/D) • x ∈ formalSet 1 (Fin.append (fun i => scaleRow D hD (s.aux.rows i)) P.rows) ↔ _
    rw [formal_append, formal_integral (M := M/D) _ P.integral, Set.mem_inter_iff, Set.mem_preimage]
    apply and_congr_left'
    change (∀ i, phase 1 (scaleRow D hD (s.aux.rows i)) ((M/D) • x) ∉ (s.aux.rows i).forbid) ↔
      (∀ i, phase 1 (s.aux.rows i) (M • x) ∉ (s.aux.rows i).forbid)
    have hq (i) : (scaleRow D hD (s.aux.rows i)).q = 1 := s.aux.integral i
    refine forall_congr' fun i => ?_
    rw [phase_integral _ (hq i), phase_integral _ (s.aux.integral i), one_smul, one_smul]
    change (direction ((D:ℤ) • (s.aux.rows i).a) ((M/D) • x) ∉ (s.aux.rows i).forbid) ↔ _
    rw [direction_scale, ← direction_dilate, hdilate]
  ext x
  change ((M/D) • x ∈ ordinary n T.a ∧ (M/D) • x ∈ formalSet 1 T.aux.rows) ↔
    (((M • x ∈ ordinary n s.a ∧ M • x ∈ formalSet 1 s.aux.rows) ∧
      (M/D) • x ∈ ordinary n a) ∧ x ∈ formalSet (M/D) P.rows)
  rw [hspeed, hmasks]
  tauto

end
end Height.Work11
