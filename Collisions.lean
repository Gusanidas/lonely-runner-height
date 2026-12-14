module

public import Directions
public import ThreeSpeed
public import Selection
public import Mathlib.Data.Fin.VecNotation

@[expose] public section

/-! The actual tuple alphabet for §3, including both coefficients on the
pivot. Preserve all labels until the final finite hitting-set argument. -/
namespace LonelyRunner.FirstFailure.ThreeSpeed
open Finset
variable {l r A J p q : ℕ}

abbrev Entry (r A J : ℕ) := Fin r × Fin A × Fin J
abbrev Label (l A J : ℕ) := Fin l × Entry l A J × Entry l A J

def lin (x : Entry r A J) : ℤ := x.2.1.val + 1
def geom (q : ℕ) (x : Entry r A J) : ℤ := (q:ℤ) ^ x.2.2.val

def vec (q : ℕ) (u : Fin r → ℤ) (i : Fin r) (x : Entry r A J) : ℤ :=
  lin x * u i + geom q x * u x.1

noncomputable def score (q : ℕ) (e : Fin r → ℝ) (i : Fin r) (x : Entry r A J) : ℝ :=
  lin x * e i + geom q x * e x.1

noncomputable def cell (q : ℕ) (e : Fin r → ℝ) (i : Fin r) (x : Entry r A J) : ℤ :=
  ⌊4 * score q e i x⌋

lemma weights (hq : 1 < q) (hA : q^(J-1) ≤ A) (x : Entry r A J) :
    0 < lin x ∧ lin x ≤ A ∧ 0 < geom q x ∧ geom q x ≤ A := by
  have h := (Nat.pow_le_pow_right (by omega : 0 < q)
    (show x.2.2.val ≤ J - 1 by omega)).trans hA
  unfold lin geom
  exact ⟨by omega, by omega, by positivity, by exact_mod_cast h⟩

lemma spaced (hq : 1 < q) (x y : Entry r A J) :
    geom q x = geom q y ∨ geom q x * q ≤ geom q y ∨ geom q y * q ≤ geom q x := by
  have step (a b : ℕ) (lt : a < b) : (q:ℤ)^a * q ≤ (q:ℤ)^b := by
    rw [← pow_succ]
    exact_mod_cast Nat.pow_le_pow_right (show 0 < q by omega) lt
  rcases lt_trichotomy x.2.2.val y.2.2.val with h|h|h
  · exact Or.inr (Or.inl (step _ _ h))
  · exact Or.inl (by unfold geom; rw [h])
  · exact Or.inr (Or.inr (step _ _ h))

/-- Select one representative per value and use the two-coordinate
injectivity lemma on the resulting row. -/
theorem pivot_entries (u m : Fin r → ℤ) (i : Fin r) (T : Finset (Fin r))
    (hu : u i ≠ 0) (hq : 1 < q) (hA : q^(J-1) ≤ A)
    (ht : 0 < (T.image (proj u m i)).card)
    (ratio : ∀ j ∈ T, ∀ k ∈ T, 0 < proj u m i k ∧ proj u m i j < q * proj u m i k) :
    ∃ R : Finset (Entry r A J), R.card = (T.image (proj u m i)).card * (A*J) ∧
    ∀ x ∈ R, ∀ y ∈ R, x ≠ y →
      ¬ (vec q u i x = vec q u i y ∧ vec q m i x = vec q m i y) := by
  let d := proj u m i
  obtain ⟨U, sub, inj, eq⟩ := exists_subset_injOn_image_eq_of_surjOn (f := d)
    (T : Set _) (T.image d) (by rw [coe_image]; exact Set.surjOn_image ..)
  have count := (congrArg Finset.card eq.symm).trans (card_image_iff.mpr inj)
  obtain ⟨a, ha, amin⟩ := exists_min_image T d (image_nonempty.mp (card_pos.mp ht))
  obtain ⟨b, hb, bmax⟩ := exists_max_image T d (image_nonempty.mp (card_pos.mp ht))
  refine ⟨U ×ˢ univ, by rw [card_product, ← count]; simp [d], ?_⟩
  rintro x hx y hy ne ⟨h₁,h₂⟩
  have hx' := (mem_product.mp hx).1
  have hy' := (mem_product.mp hy).1
  have eqv := combination_injective (ι := ↥U) (v := fun j => u j.val) (n := fun j => m j.val)
    (u := u i) (m := m i) (q := q) (D := d a) (E := d b)
    (j := ⟨x.1,hx'⟩) (k := ⟨y.1,hy'⟩) hu (ratio b hb a ha).1 (ratio b hb a ha).2
    (fun j => ⟨amin _ (sub j.property), bmax _ (sub j.property)⟩)
    (fun j k h => Subtype.ext (inj j.property k.property h))
    (weights hq hA x).2.2.1 (weights hq hA y).2.2.1 (spaced hq x y) h₁ h₂
  obtain ⟨hlin, hg, hj⟩ := eqv
  apply ne
  refine Prod.ext (congrArg Subtype.val hj) (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
  · unfold lin at hlin
    omega
  · have h : q ^ x.2.2.val = q ^ y.2.2.val := by unfold geom at hg; exact_mod_cast hg
    exact (pow_right_strictMono₀ hq).injective h

lemma bin_bound (e : Fin r → ℝ) (i : Fin r) (R : Finset (Entry r A J))
    (hq : 1 < q) (hA : q^(J-1) ≤ A) (hp : 0 < p)
    (near : ∀ j, |e j| ≤ p) :
    (R.image (cell q e i)).card ≤ 17*(A*p) := by
  let b := 8 * (A:ℤ) * p
  have sub : R.image (cell q e i) ⊆ Icc (-b) b := by
    intro z hz
    obtain ⟨x, _, rfl⟩ := mem_image.mp hz
    obtain ⟨ha, ha', hb, hb'⟩ := weights hq hA x
    have term (a : ℤ) (lo : 0 < a) (hi : a ≤ A) (j : Fin r) :
        |(a:ℝ) * e j| ≤ (A:ℝ) * p := by
      rw [abs_mul, abs_of_pos (by exact_mod_cast lo : (0:ℝ) < a)]
      exact mul_le_mul (by exact_mod_cast hi) (near j) (abs_nonneg _) (by positivity)
    have h : |score q e i x| ≤ (A:ℝ) * p + A*p :=
      (abs_add_le ..).trans (add_le_add (term _ ha ha' i) (term _ hb hb' x.1))
    rw [abs_le] at h
    apply mem_Icc.mpr
    constructor
    · apply Int.le_floor.mpr
      unfold b
      push_cast
      linarith
    · have hi : 4 * score q e i x ≤ (b:ℝ) := by unfold b; push_cast; linarith
      simpa only [cell, Int.floor_intCast] using Int.floor_le_floor hi
  refine (card_le_card sub).trans ?_
  rw [Int.card_Icc]
  have ha : 0 < A := lt_of_lt_of_le (by positivity) hA
  have h := Nat.mul_pos ha hp
  unfold b
  rw [show 8 * (A:ℤ) * p + 1 - -(8 * A * p) = ↑(16*(A*p)+1:ℕ) by push_cast; ring,
    Int.toNat_natCast]
  omega

def relabel (f : Fin r → Fin l) (x : Entry r A J) : Entry l A J := (f x.1, x.2)
def label (f : Fin r → Fin l) (z : Σ _i : Fin r, Entry r A J × Entry r A J) : Label l A J :=
  (f z.1, relabel f z.2.1, relabel f z.2.2)

lemma label_inj {f : Fin r → Fin l} (hf : Function.Injective f) :
    Function.Injective (label (A := A) (J := J) f) := by
  rintro ⟨i,⟨j,a⟩,⟨k,b⟩⟩ ⟨i',⟨j',a'⟩,⟨k',b'⟩⟩ he
  simp only [label, relabel, Prod.mk.injEq, hf.eq_iff] at he
  obtain ⟨rfl, ⟨rfl,rfl⟩, rfl, rfl⟩ := he
  rfl

def frequency (q : ℕ) (v : Fin l → ℕ) (z : Label l A J) : ℤ :=
  vec q (fun i => v i) z.1 z.2.1 - vec q (fun i => v i) z.1 z.2.2

lemma coord (q : ℕ) (u m : Fin r → ℤ) (N t : ℝ) (i : Fin r) (x : Entry r A J) :
    score q (err u m N t) i x = N * ((vec q u i x:ℝ)*t - vec q m i x) := by
  unfold score err vec
  push_cast
  ring

theorem from_collision (c : Record l r A p) (v : Fin l → ℕ) {N t : ℝ} {m : Fin r → ℤ}
    (hq : 1 < q) (hA : q^(J-1) ≤ A) (hN : 1 ≤ N) (enc : encodes c v N t m)
    (i : Fin r) (x y : Entry r A J)
    (diff : let u := fun j => (v (c j).1 : ℤ)
            ¬ (vec q u i x = vec q u i y ∧ vec q m i x = vec q m i y))
    (hit : let e := err (fun j => (v (c j).1 : ℤ)) m N t
           cell q e i x = cell q e i y) :
    witness c v N (frequency q v (label (fun j => (c j).1) ⟨i,x,y⟩)) := by
  let u := fun j => (v (c j).1 : ℤ)
  let e := err u m N t
  have small : |score q e i x - score q e i y| < 1/4 := by
    have a := Int.floor_le (4*score q e i x)
    have b := Int.lt_floor_add_one (4*score q e i x)
    change ⌊4*score q e i x⌋ = ⌊4*score q e i y⌋ at hit
    rw [hit] at a b
    have d := Int.floor_le (4*score q e i y)
    have f := Int.lt_floor_add_one (4*score q e i y)
    rw [abs_lt]
    constructor <;> linarith
  have hn : 0 < N := by linarith
  change witness c v N (vec q u i x - vec q u i y)
  refine ⟨?_, t, m, ![i,x.1,y.1], ![lin x-lin y, geom q x, -geom q y], enc, ?_, ?_, ?_⟩
  · unfold e at small
    rw [coord, coord, ← mul_sub, abs_mul, abs_of_pos hn, mul_comm, ← lt_div_iff₀ hn] at small
    rw [show (1:ℝ)/4/N = 1/N/4 by ring] at small
    exact (collision_test (m' := vec q m i x) (n' := vec q m i y) (t' := t)
      (by positivity) (one_div_le_one_div_of_le (by norm_num) hN |>.trans (by norm_num))
      diff small (by rw [sub_self, abs_zero]; positivity)).1
  · obtain ⟨ha,hb,hc,hd⟩ := weights hq hA x
    obtain ⟨he,hf,hg,hh⟩ := weights hq hA y
    intro k
    fin_cases k <;> simp [abs_le] <;> omega
  · simp [combination, Fin.sum_univ_three, vec, u]
    ring
  · convert small using 2
    simp [Fin.sum_univ_three, e, score, err, u]
    ring

#print axioms pivot_entries
#print axioms from_collision
end LonelyRunner.FirstFailure.ThreeSpeed
