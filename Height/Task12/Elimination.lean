module

public import Height.Round3
public import Height.Task7.Representation

@[expose] public section

namespace Height.Work12

open Finset MeasureTheory Removal Schedule

noncomputable section

variable {n X h : ℕ} {V : Speeds}

lemma empty_width {d : ℕ} (P : Masks d) (hP : P.m = 0) : P.width = 0 := by
  have : IsEmpty (Fin P.m) := by rw [hP]; infer_instance
  simp [Masks.width]

lemma clear_cost (s : State n V) : s.clear.cost ≤ s.cost := by
  change 1 + (∑ i, 2 * size (s.a i)) + (Masks.empty s.d).cost ≤ s.cost
  rw [show (Masks.empty s.d).cost = 0 by simp [Masks.empty, Masks.cost], add_zero]
  exact Nat.le_add_right _ _

lemma deficit_mono {s t : State n V} (hst : s.B ⊆ t.B) : t.deficit ≤ s.deficit :=
  card_le_card (sdiff_subset_sdiff (Subset.rfl) hst)

lemma deficit_card (s : State n V) (hV : Valid (n+1) V) : s.deficit + s.B.card = n := by
  have hv : V.card = n := by have := hV.2; omega
  exact (card_sdiff_add_card_eq_card s.sub).trans hv

lemma actual_le_one (s : State n V) : s.actual ≤ 1 := by
  calc
    _ ≤ volume.real (Set.univ : Set UnitAddCircle) := measureReal_mono (Set.subset_univ _)
    _ = _ := by simp [measureReal_def]

lemma actual_zero (s : State n V) (hw : WeakCover (n+1) V) (hzero : s.deficit = 0) :
    s.actual = 0 := by
  have hB : V ⊆ s.B := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hzero)
  have he : orbit s.b ⁻¹' s.event = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro t ht
    obtain ⟨v, hv, hb⟩ := hw (s.L • t)
    let i : ↥s.B := ⟨v, hB hv⟩
    have hn : direction (s.a i) (orbit s.b t) ∉ Model.block (n+1) := ht.1 i
    apply hn
    rw [direction, Work2.pairing, ← s.eqn i, mul_smul]
    change ‖(s.L:ℤ) • ((v:ℤ) • t)‖ ≤ 1/(((n+1:ℕ):ℝ))
    rw [natCast_zsmul, natCast_zsmul, smul_comm s.L v]
    exact hb
  simp [State.actual, he]

private lemma signed_row {d : ℕ} (a b c : Vec (d+1)) (j : Fin (d+1))
    (hr : dot c b = 0) {v L : ℕ} (hv : (L:ℤ) * (v:ℤ) = dot a b) :
    ((c j).natAbs * L : ℕ) * (v:ℤ) =
      dot (fun i => ((c j).natAbs:ℤ) * a (j.succAbove i) -
        (c j).sign * c (j.succAbove i) * a j) (fun i => b (j.succAbove i)) := by
  have he : (c j).sign * c j = ((c j).natAbs : ℤ) := Int.sign_mul_self_eq_natAbs _
  simp only [dot, Fin.sum_univ_succAbove _ j] at hv hr
  simp only [Nat.cast_mul, dot, sub_mul, sum_sub_distrib]
  calc
    _ = ((c j).natAbs:ℤ) * ((L:ℤ)*v) - ((c j).sign * a j) * (0:ℤ) := by ring
    _ = _ := by
      rw [hv, ← hr, mul_add, mul_add, mul_sum, mul_sum]
      rw [show ((c j).natAbs:ℤ) * (a j * b j) = (c j).sign * a j * (c j * b j) by rw [← he]; ring,
        add_sub_add_left_eq_sub]
      congr 1 <;> apply sum_congr rfl <;> intro i _ <;> ring

private lemma eliminate_at {d : ℕ} (s : State n V) (hd : s.d = d+1)
    (hV : Valid (n+1) V) (hn : 1 ≤ n) (hs : s.cost ≤ 2^h)
    (c : Vec (d+1)) (hc : size c ≤ 2^(h+X^128))
    (hr : dot c (fun i => s.b (Fin.cast hd.symm i)) = 0)
    (j : Fin (d+1)) (hj : c j ≠ 0) :
    ∃ t : State n V, t.B = s.B ∧ t.d = d ∧ t.aux.m = 0 ∧
      t.cost ≤ 2^(2*h+X^128+Nat.clog 2 (6*n)) := by
  let b : Vec (d+1) := fun i => s.b (Fin.cast hd.symm i)
  let a : ↥s.B → Vec (d+1) := fun v i => s.a v (Fin.cast hd.symm i)
  let b' : Vec d := fun i => b (j.succAbove i)
  let a' : ↥s.B → Vec d := fun v i =>
    ((c j).natAbs:ℤ) * a v (j.succAbove i) - (c j).sign * c (j.succAbove i) * a v j
  let L' := (c j).natAbs * s.L
  have hL : 0 < L' := mul_pos (Int.natAbs_pos.mpr hj) s.pos
  have hv (v : ↥s.B) : (s.L:ℤ) * (v.val:ℤ) = dot (a v) b := by
    rw [s.eqn]
    exact ((finCongr hd.symm).sum_comp (fun i => s.a v i * s.b i)).symm
  have he (v : ↥s.B) : (L':ℤ) * (v.val:ℤ) = dot (a' v) b' :=
    signed_row (a v) b c j hr (hv v)
  have hnz (v : ↥s.B) : a' v ≠ 0 := by
    intro hz
    have hvpos := hV.1 v.val (s.sub v.property)
    have hmul : (0:ℤ) < (L':ℤ) * (v.val:ℤ) := by exact_mod_cast mul_pos hL hvpos
    rw [he v, hz] at hmul
    simp [dot] at hmul
  have hd' : 1 ≤ d := by
    by_contra! hzero
    obtain ⟨v, hv⟩ := s.nonempty
    exact hnz ⟨v,hv⟩ (funext fun i => False.elim (by have := i.isLt; omega))
  let t : State n V := ⟨d, hd', b', L', hL, s.B, s.nonempty, s.sub, a', hnz, he, Masks.empty d⟩
  refine ⟨t, rfl, rfl, rfl, ?_⟩
  let W := (2:ℕ)^h
  let T := (2:ℕ)^(h+X^128)
  let H := W*T
  have hH : 1 ≤ H := Nat.succ_le_of_lt (by dsimp [H,W,T]; positivity)
  have hsig : (c j).sign.natAbs = 1 := by
    rcases lt_or_gt_of_ne hj with hneg | hpos
    · simp [Int.sign_eq_neg_one_of_neg hneg]
    · simp [Int.sign_eq_one_of_pos hpos]
  have ha (v : ↥s.B) : size (s.a v) ≤ W := by
    have hsum := single_le_sum (f := fun i => 2 * size (s.a i))
      (fun _ _ => Nat.zero_le _) (mem_univ v)
    have hc' : (∑ i, 2 * size (s.a i)) ≤ s.cost := by unfold State.cost; omega
    exact (show size (s.a v) ≤ 2 * size (s.a v) by omega).trans (hsum.trans (hc'.trans hs))
  have hrow (v : ↥s.B) : size (a' v) ≤ 2*H := by
    apply Work2.size_le.mpr
    intro i
    change (((c j).natAbs:ℤ) * a v (j.succAbove i) -
      (c j).sign * c (j.succAbove i) * a v j).natAbs ≤ 2*H
    refine (Int.natAbs_sub_le _ _).trans ?_
    simp only [Int.natAbs_mul, Int.natAbs_natCast, hsig, one_mul]
    have h₁ := Nat.mul_le_mul (Work2.size_le.mp hc j) (Work2.size_le.mp (ha v) (Fin.cast hd.symm (j.succAbove i)))
    have h₂ := Nat.mul_le_mul (Work2.size_le.mp hc (j.succAbove i)) (Work2.size_le.mp (ha v) (Fin.cast hd.symm j))
    rw [mul_comm T W] at h₁ h₂
    change _ + _ ≤ 2*(W*T)
    exact (Nat.add_le_add h₁ h₂).trans (by omega)
  have hB : s.B.card ≤ n := by have := deficit_card s hV; omega
  have hsum : (∑ i : ↥s.B, 2 * size (a' i)) ≤ n*(4*H) := by
    calc
      _ ≤ ∑ _ : ↥s.B, 4*H := sum_le_sum fun i _ => by have := hrow i; omega
      _ = s.B.card*(4*H) := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ hB
  have hnH : 1 ≤ n*H := Nat.mul_pos (by omega) (by omega)
  have hcost : t.cost ≤ (6*n)*H := by
    change 1 + (∑ i : ↥s.B, 2 * size (a' i)) + (Masks.empty d).cost ≤ _
    rw [show (Masks.empty d).cost = 0 by simp [Masks.empty, Masks.cost], add_zero]
    calc
      _ ≤ 1+n*(4*H) := by omega
      _ = 1+4*(n*H) := by ring
      _ ≤ 6*(n*H) := by omega
      _ = _ := by ring
  refine hcost.trans ?_
  have hlog := Nat.le_pow_clog (by decide : 1 < 2) (6*n)
  have hpow : H = 2^(2*h+X^128) := by
    dsimp [H,W,T]
    rw [← pow_add]
    congr 1
    omega
  rw [hpow, pow_add 2 (2*h+X^128), mul_comm (2^(2*h+X^128))]
  exact Nat.mul_le_mul_right _ hlog

/-- Remove a pivot coordinate, with the signed substitution and the entire
ordinary speed set retained. All auxiliary masks are discarded. -/
lemma eliminate_state (s : State n V) (hV : Valid (n+1) V)
    (hn : 1 ≤ n) (hs : s.cost ≤ 2^h) (hf : ¬ s.clean X h) :
    ∃ t : State n V, t.B = s.B ∧ t.d < s.d ∧ t.aux.m = 0 ∧
      t.cost ≤ 2^(2*h+X^128+Nat.clog 2 (6*n)) := by
  obtain ⟨c, hc, hr, hnz⟩ : ∃ c, size c ≤ 2^(h+X^128) ∧ dot c s.b = 0 ∧ c ≠ 0 := by
    simp only [State.clean, FreeTo, not_forall] at hf
    obtain ⟨c,hc,hr,hn⟩ := hf
    exact ⟨c,hc,hr,hn⟩
  obtain ⟨j, hj⟩ : ∃ j, c j ≠ 0 := by
    by_contra! he
    exact hnz (funext he)
  obtain ⟨d, hd⟩ : ∃ d, s.d = d+1 := ⟨s.d-1, by have := s.dimPos; omega⟩
  let e := finCongr hd.symm
  let c' : Vec (d+1) := c ∘ e
  have hc' : size c' ≤ 2^(h+X^128) := Work2.size_le.mpr fun i => Work2.size_le.mp hc (e i)
  have hr' : dot c' (fun i => s.b (Fin.cast hd.symm i)) = 0 :=
    (e.sum_comp (fun i => c i * s.b i)).trans hr
  obtain ⟨t, hB, ht, hm, hcost⟩ :=
    eliminate_at s hd hV hn hs c' hc' hr' (e.symm j) (by simpa [c'] using hj)
  exact ⟨t, hB, by omega, hm, hcost⟩

end
end Height.Work12
