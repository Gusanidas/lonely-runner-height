module

public import Height.Round2
public import Height.Assembly.Comparison

public section

namespace Height.Work7

open Finset Model
open scoped Classical

variable {d x : ℕ} {B : Speeds} {b : Vec d}

lemma update_mono : x ≤ x^128 :=
  Nat.le_self_pow (by decide) x

private lemma update_exponent (hx : 4 ≤ x) : 1 + x + x^114 ≤ x^128 := by
  have h₁ : x ≤ x^114 := Nat.le_self_pow (by decide) _
  have h₂ : 3 ≤ x^14 := (show 3 ≤ x by omega).trans (Nat.le_self_pow (by decide) _)
  calc
    _ ≤ 3 * x^114 := by omega
    _ ≤ x^14 * x^114 := Nat.mul_le_mul_right _ h₂
    _ = _ := by rw [← pow_add]

lemma relation_le_update (hx : 4 ≤ x) : 2^(x^114) ≤ 2^(x^128) :=
  Nat.pow_le_pow_right (by decide) (by have := update_exponent hx; omega)

lemma normalize_denominator {v : ℕ} (a : Vec d) (b : Vec d) (p : ℤ)
    (hp : p ≠ 0) (h : p * (v:ℤ) = dot a b) :
    ∃ c : Vec d, size c = size a ∧ ((p.natAbs:ℕ):ℤ) * v = dot c b := by
  rcases lt_or_gt_of_ne hp with hn | hp
  · refine ⟨-a, by simp [size], ?_⟩
    have he : (p.natAbs : ℤ) = -p := by
      rw [Int.natCast_natAbs, abs_of_neg hn]
    rw [he]
    simpa [dot, neg_mul, ← sum_neg_distrib] using congrArg Neg.neg h
  · exact ⟨a, rfl, by simpa [Int.natCast_natAbs, abs_of_pos hp] using h⟩

private lemma eliminate_at {d : ℕ} {B : Speeds} {b : Vec (d+1)} (hx : 4 ≤ x)
    (hB : Represents B b x) (c : Vec (d+1)) (hc : size c ≤ 2^(x^114))
    (hr : dot c b = 0) (j : Fin (d+1)) (hj : c j ≠ 0) :
    Represents B (fun i => b (j.succAbove i)) (x^128) := by
  refine ⟨fun i => hB.1 _, fun v hv => ?_⟩
  obtain ⟨a, q, hq, hq', ha, hv⟩ := hB.2 v hv
  let a' : Vec d := fun i => a (j.succAbove i) * c j - a j * c (j.succAbove i)
  have he : ((q:ℤ) * c j) * (v:ℤ) = dot a' (fun i => b (j.succAbove i)) := by
    simp only [dot, Fin.sum_univ_succAbove _ j] at hv hr
    simp only [dot, a', sub_mul, sum_sub_distrib]
    calc
      _ = c j * ((q:ℤ) * v) - a j * (0:ℤ) := by ring
      _ = _ := by
        rw [hv, ← hr, mul_add, mul_add, mul_sum, mul_sum]
        rw [show c j * (a j * b j) = a j * (c j * b j) by ring, add_sub_add_left_eq_sub]
        congr 1 <;> apply sum_congr rfl <;> intro i _ <;> ring
  obtain ⟨a'', ha'', he'⟩ := normalize_denominator a' _ _ (mul_ne_zero (by exact_mod_cast (by omega : q ≠ 0)) hj) he
  have hheight : 2 * (2^x * 2^(x^114)) ≤ 2^(x^128) := by
    calc
      _ = 2^(1 + x + x^114) := by simp only [pow_add, pow_one, mul_assoc]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (update_exponent hx)
  have hp := (Work2.size_le.mp hc j)
  refine ⟨a'', ((q:ℤ) * c j).natAbs, ?_, ?_, ?_, he'⟩
  · rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.mul_pos (by omega) (Int.natAbs_pos.mpr hj)
  · rw [Int.natAbs_mul, Int.natAbs_natCast]
    exact (Nat.mul_le_mul hq' hp).trans (by omega)
  · rw [ha'']
    apply Work2.size_le.mpr
    intro i
    exact (Int.natAbs_sub_le _ _).trans <| (by
      simp only [Int.natAbs_mul]
      exact (Nat.add_le_add
        (Nat.mul_le_mul (Work2.size_le.mp ha _) hp)
        (Nat.mul_le_mul (Work2.size_le.mp ha _) (Work2.size_le.mp hc _))).trans (by omega))

/-- Eliminate one generator while keeping every represented speed. -/
lemma eliminate (hx : 4 ≤ x) (hB : Represents B b x) (hf : ¬ FreeTo b (2^(x^114))) :
    ∃ d' < d, ∃ b' : Vec d', Represents B b' (x^128) := by
  obtain ⟨c, hc, hr, hn⟩ : ∃ c, size c ≤ 2^(x^114) ∧ dot c b = 0 ∧ c ≠ 0 := by
    simp only [FreeTo, not_forall] at hf
    obtain ⟨c, hc, hr, hn⟩ := hf
    exact ⟨c, hc, hr, hn⟩
  obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  cases d with
  | zero => exact Fin.elim0 j
  | succ d =>
    exact ⟨d, Nat.lt_succ_self _, _, eliminate_at hx hB c hc hr j hj⟩

lemma dot_append {k : ℕ} (a b : Vec d) (c g : Vec k) :
    dot (Fin.append a c) (Fin.append b g) = dot a b + dot c g := by
  simp [dot, Fin.sum_univ_add]

lemma size_append {k K : ℕ} {a : Vec d} {c : Vec k}
    (ha : size a ≤ K) (hc : size c ≤ K) : size (Fin.append a c) ≤ K := by
  apply Work2.size_le.mpr
  exact Fin.addCases (fun i => by simpa using Work2.size_le.mp ha i)
    (fun i => by simpa using Work2.size_le.mp hc i)

/-- Append new generators. The old witnesses acquire zero coefficients. -/
lemma adjoin {k y : ℕ} {A : Speeds} (hB : Represents B b x) (hxy : x ≤ y)
    (g : Vec k) (hg : ∀ i, ∃ v ∈ A, g i = (v:ℤ))
    (hA : ∀ v ∈ A, ∃ (q : ℕ) (a : Vec d) (c : Vec k),
      1 ≤ q ∧ q ≤ 2^y ∧ size a ≤ 2^y ∧ size c ≤ 2^y ∧ (q:ℤ) * v = dot a b + dot c g) :
    Represents (B ∪ A) (Fin.append b g) y := by
  constructor
  · exact Fin.addCases
      (fun i => by obtain ⟨v, hv, he⟩ := hB.1 i; exact ⟨v, mem_union_left _ hv, by simpa using he⟩)
      (fun i => by obtain ⟨v, hv, he⟩ := hg i; exact ⟨v, mem_union_right _ hv, by simpa using he⟩)
  · intro v hv
    rcases mem_union.mp hv with hv | hv
    · obtain ⟨a, q, hq, hq', ha, he⟩ := hB.2 v hv
      have hh : (2:ℕ)^x ≤ 2^y := Nat.pow_le_pow_right (by decide) hxy
      refine ⟨Fin.append a 0, q, hq, hq'.trans hh, size_append (ha.trans hh) ?_, ?_⟩
      · exact Work2.size_le.mpr (by simp)
      · rw [dot_append]
        simpa [dot] using he
    · obtain ⟨q, a, c, hq, hq', ha, hc, he⟩ := hA v hv
      exact ⟨Fin.append a c, q, hq, hq', size_append ha hc, by rwa [dot_append]⟩

/-- A relation on a set with no smaller exceptional support uses every vertex. -/
lemma full_relation {I : Speeds} (hI : Exceptional b x I)
    (hmin : ∀ u ∈ I, ¬ Exceptional b x (I.erase u)) :
    ∃ (h : ℕ → ℤ) (c : Vec d), (∀ v ∈ I, h v ≠ 0) ∧
      (∀ v ∈ I, (h v).natAbs ≤ 2^(x^114)) ∧ size c ≤ 2^(x^114) ∧
      (∑ v ∈ I, h v * (v:ℤ)) = dot c b := by
  obtain ⟨h, c, ⟨w, hw, hn⟩, ha, hc, he⟩ := hI
  refine ⟨h, c, fun u hu hz => hmin u hu ?_, ha, hc, he⟩
  refine ⟨h, c, ⟨w, mem_erase.mpr ⟨fun e => hn (e ▸ hz), hw⟩, hn⟩,
    fun v hv => ha v (mem_of_mem_erase hv), hc, ?_⟩
  have hs := sum_erase_add (s := I) (f := fun v => h v * (v:ℤ)) hu
  simpa [hz, he] using hs

end Height.Work7
