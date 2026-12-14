module

public import Height.Task3.Matching
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-! Bounded expressions valid simultaneously for all rational solutions.
Labels are indexed by the underlying vertex from the outset. -/
@[expose] public section
namespace Height.Work3
open Finset
variable {m r d T A : ℕ} {B : Matrix (Fin r) (Fin m) ℤ} {C : Matrix (Fin r) (Fin d) ℤ}
  {S : Finset (Fin m)}

def Solves (B : Matrix (Fin r) (Fin m) ℤ) (C : Matrix (Fin r) (Fin d) ℤ)
    (v : Fin m → ℚ) (b : Fin d → ℚ) :=
  ∀ i, (∑ j, (B i j : ℚ) * v j) = ∑ l, (C i l : ℚ) * b l

def Formula (B : Matrix (Fin r) (Fin m) ℤ) (C : Matrix (Fin r) (Fin d) ℤ)
    (S : Finset (Fin m)) (A : ℕ) (j : Fin m) (q : ℤ) (a : Fin d → ℤ) (w : S → ℤ) :=
  q ≠ 0 ∧ q.natAbs ≤ A ∧ (∀ l, (a l).natAbs ≤ A) ∧ (∀ k, (w k).natAbs ≤ A) ∧
  ∀ v b, Solves B C v b →
    (q : ℚ) * v j = (∑ l, (a l : ℚ) * b l) + ∑ k, (w k : ℚ) * v k.val

private def Known (B : Matrix (Fin r) (Fin m) ℤ) (C : Matrix (Fin r) (Fin d) ℤ)
    (S : Finset (Fin m)) (A : ℕ) (j : Fin m) :=
  ∃ q a w, Formula B C S A j q a w

private lemma label (B : Matrix (Fin r) (Fin m) ℤ) (C : Matrix (Fin r) (Fin d) ℤ)
    (z : S) (hA : 1 ≤ A) :
    Formula B C S A z.val 1 (fun _ => 0) (fun k => if k = z then 1 else 0) := by
  refine ⟨one_ne_zero, hA, by simp, ?_, ?_⟩
  · intro k
    dsimp only
    split <;> simp [hA]
  · intro v b _
    simp [ite_mul]

private lemma linkEquation {j k z} (h : Link B j k z) (C : Matrix (Fin r) (Fin d) ℤ) :
    ∃ i, B i j ≠ 0 ∧ ∀ v b, Solves B C v b →
      (B i j : ℚ)*v j + (B i k : ℚ)*v k + (B i z : ℚ)*v z = ∑ l, (C i l : ℚ)*b l := by
  obtain ⟨hjk, hjz, hkz, i, hi⟩ := h
  refine ⟨i, in_support.mp (by rw [hi]; simp), fun v b hv => ?_⟩
  have he : (∑ a ∈ support B i, (B i a : ℚ) * v a) = ∑ l, (C i l : ℚ)*b l := by
    rw [← hv i]
    exact sum_subset (subset_univ _) fun a _ ha => by
      have h0 : B i a = 0 := by simpa using ha
      simp [h0]
  rw [hi, sum_insert (by simp [hjk, hjz]), sum_insert (by simp [hkz]), sum_singleton,
    ← add_assoc] at he
  exact he

lemma mul_bound {a b : ℤ} {s t : ℕ} (ha : a.natAbs ≤ s) (hb : b.natAbs ≤ t) :
    (a*b).natAbs ≤ s*t := by rw [Int.natAbs_mul]; exact Nat.mul_le_mul ha hb

private lemma solveLink (hB : ∀ i j, (B i j).natAbs ≤ T)
    (hC : ∀ i j, (C i j).natAbs ≤ T) {j k} (z : S)
    (h : Link B j k z.val) (hk : Known B C S A k) : Known B C S (3*T*A) j := by
  obtain ⟨i, hij, he⟩ := linkEquation h C
  obtain ⟨q, a, w, hq, hqA, ha, hw, hv⟩ := hk
  refine ⟨B i j*q, fun l => q*C i l - B i k*a l,
    fun l => -(B i k*w l + if l = z then B i z.val*q else 0),
    mul_ne_zero hij hq, ?_, ?_, ?_, ?_⟩
  · exact (mul_bound (hB _ _) hqA).trans (by rw [mul_assoc]; omega)
  · intro l
    refine (Int.natAbs_sub_le _ _).trans ((Nat.add_le_add ((mul_bound hqA (hC _ _)).trans_eq (Nat.mul_comm A T))
      (mul_bound (hB _ _) (ha l))).trans ?_)
    rw [mul_assoc]; omega
  · intro l
    rw [Int.natAbs_neg]
    have hite : (if l = z then B i z.val*q else 0).natAbs ≤ T*A := by
      split
      · exact mul_bound (hB _ _) hqA
      · simp
    refine (Int.natAbs_add_le _ _).trans ((Nat.add_le_add (mul_bound (hB _ _) (hw l))
      hite).trans ?_)
    rw [mul_assoc]; omega
  · intro v b hs
    simp only [Int.cast_mul, Int.cast_sub, Int.cast_neg, Int.cast_add, apply_ite Int.cast,
      Int.cast_zero, sub_mul, add_mul, neg_mul, ite_mul, zero_mul, mul_assoc, sum_sub_distrib,
      sum_neg_distrib, sum_add_distrib, Fintype.sum_ite_eq', ← mul_sum]
    have hc := he v b hs
    have ha' := hv v b hs
    linear_combination (q : ℚ) * hc - (B i k : ℚ) * ha'

private lemma derive (hT : 1 ≤ T) (hB : ∀ i j, (B i j).natAbs ≤ T)
    (hC : ∀ i j, (C i j).natAbs ≤ T) {L R} (hr : Run B L R) (hs : L.toFinset ⊆ S) :
    ∀ j ∈ R, Known B C S ((3*T)^L.length) j := by
  induction hr with
  | start => simp
  | @step L R R' z _ hstep ih =>
    intro j hj
    rw [List.length_cons, pow_succ']
    have hz : z ∈ S := hs (by simp)
    have hold := ih (show L.toFinset ⊆ S from fun i hi => hs (by simp [hi]))
    rcases hstep j hj with hj|rfl|⟨k, hk, hlink⟩
    · obtain ⟨q, a, w, hq, hqA, ha, hw, hv⟩ := hold j hj
      have he : (3*T)^L.length ≤ 3*T*(3*T)^L.length := Nat.le_mul_of_pos_left _ (by omega)
      exact ⟨q, a, w, hq, hqA.trans he, fun l => (ha l).trans he, fun k => (hw k).trans he, hv⟩
    · exact ⟨_, _, _, label B C ⟨_, hz⟩ (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))⟩
    · exact solveLink hB hC ⟨z, hz⟩ hlink (hold k hk)

/-- Identity rows at every temporary vertex implement all consistency equations. -/
structure Chart (B : Matrix (Fin r) (Fin m) ℤ) (C : Matrix (Fin r) (Fin d) ℤ)
    (S : Finset (Fin m)) (A : ℕ) where
  q : Fin m → ℤ
  old : Matrix (Fin m) (Fin d) ℤ
  W : Matrix (Fin m) S ℤ
  valid : ∀ j, Formula B C S A j (q j) (old j) (W j)
  fixed : ∀ i : S, q i.val = 1 ∧ ∀ k, W i.val k = if k = i then 1 else 0

theorem chartFromRun (hT : 1 ≤ T) (hB : ∀ i j, (B i j).natAbs ≤ T)
    (hC : ∀ i j, (C i j).natAbs ≤ T) {a} (h : Can B a univ) :
    ∃ S : Finset (Fin m), S.card ≤ a ∧ Nonempty (Chart B C S ((3*T)^a)) := by
  obtain ⟨L, hL, hr⟩ := h
  let S := L.toFinset
  have he (j : Fin m) : ∃ q a' w, Formula B C S ((3*T)^a) j q a' w ∧
      ∀ hj : j ∈ S, q = 1 ∧ ∀ k, w k = if k = ⟨j, hj⟩ then 1 else 0 := by
    by_cases hj : j ∈ S
    · exact ⟨_, _, _, label B C ⟨j, hj⟩ (Nat.pow_pos (by omega)), fun _ => ⟨rfl, fun _ => rfl⟩⟩
    obtain ⟨q, u, w, hq, hb, hu, hw, hv⟩ :=
      derive hT hB hC hr (show L.toFinset ⊆ S from Subset.rfl) j (mem_univ j)
    have hle := Nat.pow_le_pow_right (by omega : 0 < 3*T) hL
    exact ⟨q, u, w, ⟨hq, hb.trans hle, fun l => (hu l).trans hle, fun k => (hw k).trans hle,
      hv⟩, fun h => (hj h).elim⟩
  choose q u w hf hw using he
  exact ⟨S, L.toFinset_card_le.trans hL, ⟨⟨q, Matrix.of u, Matrix.of w, hf,
    fun i => hw i i.property⟩⟩⟩

end Height.Work3
