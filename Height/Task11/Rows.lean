module

public import Height.Round3
public import Height.Task7.Rows
public import Height.Task8.Mean

@[expose] public section

/-! Integral rows, their common-period descriptions, and dilation of masks. -/
namespace Height.Work11

open MeasureTheory Finset Removal
noncomputable section

def speedIndex (B : Speeds) : Fin B.card ≃ ↥B := B.equivFin.symm

def integralRows {n : ℕ} {V : Speeds} (s : State n V) :
    Fin (s.B.card + s.aux.m) → Row s.d :=
  Fin.append
    (fun i : Fin s.B.card =>
      Work7.speedRow (n+1) (s.a (speedIndex s.B i)) 1 (s.nz _) (by decide))
    s.aux.rows

lemma integralRows_q {n : ℕ} {V : Speeds} (s : State n V) (i) :
    (integralRows s i).q = 1 := by
  refine Fin.addCases (fun _ => by simp [integralRows])
    (fun j => by simp [integralRows, s.aux.integral j]) i

lemma integralRows_cost {n : ℕ} {V : Speeds} (s : State n V) :
    cost (integralRows s) ≤ s.cost := by
  unfold cost State.cost Masks.cost
  rw [Fin.sum_univ_add]
  simp only [integralRows, Fin.append_left, Fin.append_right, Work7.speedRow_a]
  rw [← add_assoc]
  apply Nat.add_le_add_right
  apply Nat.add_le_add_left
  calc
    _ ≤ ∑ i : Fin s.B.card, 2 * size (s.a (speedIndex s.B i)) :=
      sum_le_sum fun i _ => Nat.mul_le_mul_right _ (Work7.speedRow_ends_card _ _ _ _ _)
    _ = _ := (speedIndex s.B).sum_comp (fun i => 2 * size (s.a i))

lemma direction_dilate {d : ℕ} (M : ℕ) (a : Vec d) (x : Torus d) :
    direction a (M • x) = M • direction a x := by
  simp only [direction, Finset.smul_sum, Pi.smul_apply]
  exact sum_congr rfl fun i _ => smul_comm _ _ _

lemma phase_integral {d M : ℕ} (r : Row d) (hq : r.q = 1) (x : Torus d) :
    phase M r x = direction r.a (M • x) := by
  simpa only [phase, hq, Nat.div_one, direction] using (direction_dilate M r.a x).symm

lemma formal_append {d m k M : ℕ} (R : Fin m → Row d) (S : Fin k → Row d) :
    formalSet M (Fin.append R S) = formalSet M R ∩ formalSet M S := by
  ext x
  change (∀ i, phase M (Fin.append R S i) x ∉ (Fin.append R S i).forbid) ↔
    (∀ i, phase M (R i) x ∉ (R i).forbid) ∧ (∀ i, phase M (S i) x ∉ (S i).forbid)
  exact ⟨fun h => ⟨fun i => by simpa using h (Fin.castAdd k i),
    fun j => by simpa using h (Fin.natAdd m j)⟩,
    fun ⟨h, h'⟩ i => Fin.addCases (fun j => by simpa using h j)
      (fun j => by simpa using h' j) i⟩

lemma formal_integral {d m M : ℕ} (R : Fin m → Row d) (hq : ∀ i, (R i).q = 1) :
    formalSet M R = (fun x : Torus d => M • x) ⁻¹' formalSet 1 R := by
  ext x
  simp only [formalSet, Set.mem_ofPred_eq, Set.mem_preimage]
  simp only [phase_integral _ (hq _), one_smul]

lemma event_rows {n : ℕ} {V : Speeds} (s : State n V) :
    formalSet 1 (integralRows s) = s.event := by
  unfold integralRows State.event
  rw [formal_append]
  congr 1
  ext x
  change (∀ i : Fin s.B.card, phase 1
      (Work7.speedRow (n+1) (s.a (speedIndex s.B i)) 1 (s.nz _) (by decide)) x
        ∉ Model.block (n+1)) ↔ ∀ j : ↥s.B, direction (s.a j) x ∉ Model.block (n+1)
  simp only [phase, Work7.speedRow_q, Nat.div_one, one_smul,
    Work7.speedRow_a, direction]
  exact ((speedIndex s.B).surjective.forall
    (p := fun j => direction (s.a j) x ∉ Model.block (n+1))).symm

lemma event_meas {n : ℕ} {V : Speeds} (s : State n V) : MeasurableSet s.event :=
  event_rows s ▸ Work2.formal_meas _ _

lemma orbit_dilate {d : ℕ} (b : Vec d) (M : ℕ) (t : UnitAddCircle) :
    M • orbit b t = orbit b (M • t) := by
  ext i
  exact smul_comm M (b i) t

lemma time_dilation (M : ℕ) (hM : 0 < M) :
    MeasurePreserving (fun t : UnitAddCircle => M • t) volume volume := by
  simpa only [natCast_zsmul] using Measure.measurePreserving_zsmul volume
    (show (M : ℤ) ≠ 0 by exact_mod_cast hM.ne')

lemma torus_dilation {d : ℕ} (M : ℕ) (hM : 0 < M) :
    MeasurePreserving (fun x : Torus d => M • x) volume volume := by
  simpa only [natCast_zsmul] using Measure.measurePreserving_zsmul (volume : Measure (Torus d))
    (show (M : ℤ) ≠ 0 by exact_mod_cast hM.ne')

lemma row_orbit {d M q L v : ℕ} {b : Vec d} {r : Row d}
    (hq : r.q = q) (hdiv : q ∣ M) (he : (q:ℤ) * ((L*v:ℕ):ℤ) = dot r.a b)
    (t : UnitAddCircle) : phase M r (orbit b t) = (L*v) • (M • t) := by
  rw [phase, Work2.pairing, hq, ← he]
  simp only [← natCast_zsmul, ← mul_smul, ← Int.natCast_mul]
  rw [← Nat.mul_assoc, Nat.div_mul_cancel hdiv, Nat.mul_comm M]

/-- Scale a row without changing its forbidden arc or its boundary points. -/
def scaleRow {d : ℕ} (D : ℕ) (hD : 0 < D) (r : Row d) : Row d :=
  { r with
    a := (D:ℤ) • r.a
    nz := by
      intro h
      apply r.nz
      funext i
      have hi : (D:ℤ) * r.a i = 0 := congrFun h i
      exact (mul_eq_zero.mp hi).resolve_left (by exact_mod_cast hD.ne') }

lemma size_scale {d : ℕ} (D : ℕ) (a : Vec d) :
    size ((D:ℤ) • a) ≤ D * size a := by
  refine Work2.size_le.mpr fun i => ?_
  change ((D:ℤ) * a i).natAbs ≤ _
  rw [Int.natAbs_mul, Int.natAbs_natCast]
  exact Nat.mul_le_mul_left _ (le_sup (f := fun j => (a j).natAbs) (mem_univ i))

lemma direction_scale {d : ℕ} (D : ℕ) (a : Vec d) (x : Torus d) :
    direction ((D:ℤ) • a) x = D • direction a x := by
  rw [direction, direction, Finset.smul_sum]
  apply sum_congr rfl
  intro i _
  change ((D:ℤ) * a i) • x i = D • (a i • x i)
  rw [mul_smul, natCast_zsmul]

lemma dot_scale {d : ℕ} (D : ℕ) (a b : Vec d) :
    dot ((D:ℤ) • a) b = (D:ℤ) * dot a b := by
  rw [dot, dot, Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  change ((D:ℤ) * a i) * b i = (D:ℤ) * (a i * b i)
  exact mul_assoc ..

def updateMasks {d : ℕ} (D : ℕ) (hD : 0 < D) (P Q : Masks d) : Masks d where
  m := P.m + Q.m
  rows := Fin.append (fun i => scaleRow D hD (P.rows i)) Q.rows
  integral i := Fin.addCases (fun j => by simp [scaleRow, P.integral j])
    (fun j => by simp [Q.integral j]) i

lemma updateMasks_width {d : ℕ} (D : ℕ) (hD : 0 < D) (P Q : Masks d) :
    (updateMasks D hD P Q).width = P.width + Q.width := by
  unfold Masks.width updateMasks
  rw [Fin.sum_univ_add]
  simp [scaleRow]

lemma updateMasks_cost {d : ℕ} (D : ℕ) (hD : 0 < D) (P Q : Masks d) :
    (updateMasks D hD P Q).cost ≤ D * P.cost + Q.cost := by
  unfold Masks.cost updateMasks
  rw [Fin.sum_univ_add, Finset.mul_sum]
  simp only [Fin.append_left, Fin.append_right, scaleRow]
  apply Nat.add_le_add_right
  apply sum_le_sum
  intro i _
  rw [mul_left_comm]
  exact Nat.mul_le_mul_left _ (size_scale D (P.rows i).a)

end
end Height.Work11
