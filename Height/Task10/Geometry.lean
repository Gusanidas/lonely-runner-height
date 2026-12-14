module

public import Height.Round3
public import Height.Task8.Primitive

@[expose] public section

/-! Primitive parallel classes and endpoint bounds on the circle. -/
namespace Height.Work10

open Finset MeasureTheory Work8
open scoped Classical
noncomputable section

abbrev Circle := UnitAddCircle

section Grouping

variable {d : ℕ}

lemma primitive_ne_zero {a : Vec d} (h : primitive a) : a ≠ 0 := by
  rintro rfl
  have hzero : (univ.gcd fun _ : Fin d => (0 : ℕ)) = 0 := gcd_eq_zero_iff.mpr (by simp)
  simp [primitive, hzero] at h

private lemma parallel_iff {a b : Vec d} :
    ¬ transverse a b ↔ ∀ i j, a i * b j = a j * b i := by
  simp [transverse]

def parallelSetoid {ι : Type*} (a : ι → Vec d) (ha : ∀ i, a i ≠ 0) : Setoid ι where
  r i j := ¬ transverse (a i) (a j)
  iseqv := by
    constructor
    · intro i
      exact parallel_iff.mpr (fun _ _ => by ring)
    · intro i j h
      exact parallel_iff.mpr (fun r s => by
        simpa only [mul_comm (a j r), mul_comm (a j s)] using (parallel_iff.mp h r s).symm)
    · intro i j k hij hjk
      obtain ⟨t, ht⟩ := Function.ne_iff.mp (ha j)
      change a j t ≠ 0 at ht
      refine parallel_iff.mpr fun r s => mul_left_cancel₀ ht ?_
      have hr := parallel_iff.mp hij r t
      have hs := parallel_iff.mp hij s t
      have hk := parallel_iff.mp hjk r s
      linear_combination a k s * hr - a k r * hs + a i t * hk

lemma transverse_left_scale {a b u : Vec d} {k : ℤ} (hk : k ≠ 0)
    (ha : ∀ i, a i = k * u i) : transverse a b ↔ transverse u b := by
  simp only [transverse, ha, mul_assoc, ne_eq, mul_right_inj' hk]

lemma transverse_comm {a b : Vec d} : transverse a b ↔ transverse b a := by
  constructor <;> rintro ⟨i, j, h⟩ <;> exact ⟨j, i, by simpa [mul_comm] using h⟩

/-- A finite index and one signed multiplier for each member of the family. -/
structure Grouping {ι : Type*} (a : ι → Vec d) where
  count : ℕ
  group : ι → Fin count
  rep : Fin count → Vec d
  prim : ∀ j, primitive (rep j)
  transv : ∀ i j, i ≠ j → transverse (rep i) (rep j)
  coeff : ι → ℤ
  coeff_ne : ∀ i, coeff i ≠ 0
  scale : ∀ i k, a i k = coeff i * rep (group i) k

def grouping {ι : Type*} [Fintype ι] (a : ι → Vec d) (ha : ∀ i, a i ≠ 0) :
    Grouping a := by
  let s := parallelSetoid a ha
  letI : Fintype (Quotient s) := Fintype.ofFinite _
  let e := Fintype.equivFin (Quotient s)
  let group (i : ι) := e (Quotient.mk s i)
  let pick (j : Fin (Fintype.card (Quotient s))) := (e.symm j).out
  have hp (j) : Quotient.mk s (pick j) = e.symm j := Quotient.out_eq _
  choose k u hk hu he using fun j => factor_direction (a (pick j)) (ha (pick j))
  have h (i : ι) : ¬ transverse (u (group i)) (a i) := by
    rw [← transverse_left_scale (hk (group i)).ne' (he (group i))]
    apply Quotient.exact (s := s)
    rw [hp]
    exact e.symm_apply_apply _
  choose c hc using fun i => parallel_multiple (hu (group i)) (h i)
  refine ⟨_, group, u, hu, ?_, c, ?_, hc⟩
  · intro i j hij
    rw [← transverse_left_scale (hk i).ne' (he i), transverse_comm,
      ← transverse_left_scale (hk j).ne' (he j), transverse_comm]
    by_contra hpar
    exact hij (e.symm.injective (by rw [← hp i, ← hp j]; exact Quotient.sound hpar))
  · intro i hz
    apply ha i
    funext t
    simp [hc i t, hz]

def Grouping.members {ι : Type*} [Fintype ι] {a : ι → Vec d}
    (G : Grouping a) (j : Fin G.count) : Finset ι :=
  univ.filter fun i => G.group i = j

@[simp] lemma Grouping.mem_members {ι : Type*} [Fintype ι] {a : ι → Vec d}
    (G : Grouping a) {i : ι} {j : Fin G.count} :
    i ∈ G.members j ↔ G.group i = j := by simp [Grouping.members]

lemma Grouping.sum_members {ι : Type*} [Fintype ι] {a : ι → Vec d}
    (G : Grouping a) {A : Type*} [AddCommMonoid A] (f : ι → A) :
    (∑ j, ∑ i ∈ G.members j, f i) = ∑ i, f i :=
  sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) f

lemma size_scale {a u : Vec d} {c : ℤ} (h : ∀ i, a i = c * u i) :
    size a = c.natAbs * size u := by
  have heq : size a = univ.sup (fun i => c.natAbs * (u i).natAbs) := by
    simp only [size, h, Int.natAbs_mul]
  rw [heq]
  apply le_antisymm
  · exact Finset.sup_le_iff.mpr fun i hi => Nat.mul_le_mul_left _ (le_sup (f := fun k => (u k).natAbs) hi)
  · by_cases hu : size u = 0
    · simp [hu]
    · obtain ⟨i, hi, he⟩ := exists_mem_eq_sup (f := fun k => (u k).natAbs)
        (s := univ) (by
          by_contra hn
          exact hu (by simp [size, not_nonempty_iff_eq_empty.mp hn]))
      rw [show size u = (u i).natAbs from he]
      exact le_sup (f := fun k => c.natAbs * (u k).natAbs) hi

lemma primitive_size_pos {a : Vec d} (h : primitive a) : 0 < size a := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (primitive_ne_zero h)
  exact (Int.natAbs_pos.mpr hi).trans_le (le_sup (f := fun k => (a k).natAbs) (mem_univ i))

lemma direction_scale {a u : Vec d} {c : ℤ} (h : ∀ i, a i = c * u i) (x : Torus d) :
    direction a x = c • direction u x := by
  simp only [direction, h, mul_smul, smul_sum]

lemma direction_nsmul (a : Vec d) (M : ℕ) (x : Torus d) :
    direction a (M • x) = M • direction a x := by
  simp only [direction, Pi.smul_apply, smul_sum, smul_comm (a _) M]

lemma phase_integral {r : Row d} (hr : r.q = 1) (M : ℕ) (x : Torus d) :
    phase M r x = direction r.a (M • x) := by
  rw [direction_nsmul, phase, hr, Nat.div_one, direction]

end Grouping

lemma fiber_endpoints (c : ℤ) (hc : c ≠ 0) (y : Circle) :
    ∃ K : Finset Circle, K.card ≤ c.natAbs ∧ ∀ x : Circle, c • x = y → x ∈ K := by
  obtain ⟨t, ht⟩ := DivisibleBy.surjective_smul Circle ℤ hc y
  change c • t = y at ht
  let f (j : Fin c.natAbs) := t + residue c.natAbs j
  refine ⟨univ.image f, card_image_le.trans (by simp), fun x hx => ?_⟩
  have hz : c • (x - t) = 0 := by rw [smul_sub, hx, ht, sub_self]
  obtain ⟨j, hj⟩ := torsion_residue (Int.natAbs_pos.mpr hc) _ (natAbs_nsmul_eq_zero.mpr hz)
  exact mem_image.mpr ⟨j, mem_univ _, by dsimp [f]; rw [← hj]; abel⟩

/-- A pullback by multiplication by a nonzero integer has at most one full
fiber of endpoints above every old endpoint. -/
def pullEnds (c : ℤ) (hc : c ≠ 0) (E : Finset Circle) : Finset Circle :=
  E.biUnion fun y => (fiber_endpoints c hc y).choose

lemma mem_pullEnds {c : ℤ} (hc : c ≠ 0) {E : Finset Circle} {x : Circle}
    (hx : c • x ∈ E) : x ∈ pullEnds c hc E :=
  mem_biUnion.mpr ⟨c • x, hx, (fiber_endpoints c hc (c • x)).choose_spec.2 x rfl⟩

lemma pullEnds_card {c : ℤ} (hc : c ≠ 0) (E : Finset Circle) :
    (pullEnds c hc E).card ≤ E.card * c.natAbs :=
  card_biUnion_le_card_mul _ _ _ (fun y _ => (fiber_endpoints c hc y).choose_spec.1)

lemma pullEnds_frontier {c : ℤ} (hc : c ≠ 0) {E : Finset Circle} {S : Set Circle}
    (hS : frontier S ⊆ (E : Set Circle)) :
    frontier ((fun x : Circle => c • x) ⁻¹' S) ⊆ (pullEnds c hc E : Set Circle) := by
  intro x hx
  exact mem_pullEnds hc (hS ((continuous_zsmul c).frontier_preimage_subset S hx))

end
end Height.Work10
