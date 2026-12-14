module

public import Height.Task11.Rows
public import Height.Assembly.Comparison

@[expose] public section

namespace Height.Work11

open MeasureTheory Finset Removal
noncomputable section

lemma room_length {n X d : ℕ} (hr : Room n X d) : (2*n)^32 ≤ 2^X := by
  apply (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) (2*n)) 32).trans
  rw [← pow_mul, mul_comm (Nat.clog 2 (2*n))]
  exact Nat.pow_le_pow_right (by decide) hr.length

lemma room_n_pos {n X d : ℕ} (hr : Room n X d) : 1 ≤ n :=
  (by decide : 1 ≤ 2^32).trans hr.large

lemma room_power {n X d r : ℕ} (hr : Room n X d) (hle : r ≤ 32) : n^r ≤ 2^X :=
  ((Nat.pow_le_pow_right (room_n_pos hr) hle).trans
    (Nat.pow_le_pow_left (by omega : n ≤ 2*n) 32)).trans (room_length hr)

lemma small_coeff {X d n : ℕ} (hr : Room n X d) : 7 ≤ (2:ℕ)^X :=
  (by decide : 7 ≤ 2^3).trans (Nat.pow_le_pow_right (by decide) (by have := hr.scale; omega))

lemma cutoff_le {n X d m C : ℕ} (hr : Room n X d) (R : Fin m → Row d)
    (hc : cost R ≤ C) : cutoff R (1/(n:ℝ)^12) ≤ C*n^25 := by
  have h₁ : (1000:ℝ)*(d:ℝ)^2 ≤ n := by
    exact_mod_cast ((Nat.mul_le_mul_right (d^2) (by decide : 1000 ≤ 2000)).trans hr.square)
  have hn : (0:ℝ) < n := by exact_mod_cast room_n_pos hr
  apply Nat.ceil_le.mpr
  push_cast
  calc
    _ = 1000 * (d:ℝ)^2 * (cost R : ℝ) * (n:ℝ)^24 := by
      field_simp
    _ ≤ (n:ℝ) * C * (n:ℝ)^24 := by
      have hc' : (cost R : ℝ) ≤ C := by exact_mod_cast hc
      gcongr
    _ = _ := by ring

lemma relation_exponent {n X d : ℕ} (hr : Room n X d) :
    3*X + X*X^110 ≤ X^128 := by
  have hx : 4 ≤ X^3 := (show 4 ≤ X by have := hr.scale; omega).trans
    (Nat.le_self_pow (by decide) _)
  have hw : X ≤ X^111 := Nat.le_self_pow (by decide) _
  calc
    _ = 3*X + X^111 := by rw [pow_succ' X 110]
    _ ≤ 4*X^111 := by omega
    _ ≤ X^3 * X^111 := Nat.mul_le_mul_right _ hx
    _ = X^114 := by rw [← pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by have := hr.scale; omega) (by decide)

lemma clean_single {n X h : ℕ} {V : Speeds} (s : State n V)
    (hr : Room n X s.d) (hf : s.clean X h) :
    FreeTo s.b (2^h*n^25) := by
  intro a ha
  apply hf a
  refine ha.trans ?_
  rw [pow_add]
  apply Nat.mul_le_mul_left
  exact (room_power hr (by decide : 25 ≤ 32)).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_self_pow (by decide) _))

lemma joint_cutoff {n X h d m : ℕ} (R : Fin m → Row d) (hr : Room n X d)
    (hc : cost R ≤ 2^h*(1+2*n^26)) :
    cutoff R (1/(n:ℝ)^12) * (n^25)^(X^110) ≤ 2^(h+X^128) := by
  have hp25 := room_power hr (by decide : 25 ≤ 32)
  have hp26 := room_power hr (by decide : 26 ≤ 32)
  have hfactor : 1+2*n^26 ≤ 2^(2*X) := by
    have hpow : 1 ≤ (2:ℕ)^X := Nat.one_le_pow _ _ (by decide)
    have ht : 1+2*n^26 ≤ 3*2^X := by omega
    refine ht.trans ?_
    rw [Nat.mul_comm 2 X, pow_mul, pow_two]
    exact Nat.mul_le_mul_right _ ((by decide : 3 ≤ 7).trans (small_coeff hr))
  have hcut : cutoff R (1/(n:ℝ)^12) ≤ 2^h*2^(2*X)*2^X :=
    (cutoff_le hr R hc).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ hfactor) hp25)
  calc
    _ ≤ (2^h*2^(2*X)*2^X)*(2^X)^(X^110) :=
      Nat.mul_le_mul hcut (Nat.pow_le_pow_left hp25 _)
    _ = 2^(h+(3*X+X*X^110)) := by
      rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]
      congr 1
      omega
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left (relation_exponent hr) _)

lemma error_pos {n X d : ℕ} (hr : Room n X d) : 0 < 1/(n:ℝ)^12 := by
  have := room_n_pos hr
  positivity

lemma error_le_one {n X d : ℕ} (hr : Room n X d) : 1/(n:ℝ)^12 ≤ 1 := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast room_n_pos hr
  exact (div_le_one (by positivity)).mpr (one_le_pow₀ hn)

theorem close_result : CloseGoal := by
  intro n X h V s hr hc hf
  let R := integralRows s
  have hcost : cost R ≤ 2^h := (integralRows_cost s).trans hc
  have hfree := clean_single s hr hf
  have hc := Height.masks s.b R (1/(n:ℝ)^12) s.dimPos (error_pos hr)
    (error_le_one hr) (integralRows_q s)
    (fun a ha => hfree a (ha.trans (cutoff_le hr R hcost)))
  simpa [close, actualSet, R, event_rows, State.actual, State.formal] using hc

lemma joint_close {n X h m M : ℕ} {V : Speeds} (s : State n V)
    (R : Fin m → Row s.d) (hr : Room n X s.d) (hM : 0 < M) (hm : m ≤ n)
    (hf : s.clean X h) (hq : ∀ i, (R i).q ∣ M ∧ (R i).q ≤ n^25)
    (hc : cost (Fin.append (integralRows s) R) ≤ 2^h*(1+2*n^26)) :
    close s.b M (Fin.append (integralRows s) R) (1/(n:ℝ)^12) := by
  have hn := room_n_pos hr
  have hQ : 1 ≤ n^25 := Nat.one_le_pow _ _ (by omega)
  have hμ : 1 ≤ (1/(n:ℝ)^12) * (2:ℝ)^X := by
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast room_power hr (by decide : 12 ≤ 32)
  have hqr (i : Fin (s.B.card+s.aux.m+m)) :
      (Fin.append (integralRows s) R i).q ∣ M ∧
      (Fin.append (integralRows s) R i).q ≤ n^25 :=
    Fin.addCases (fun j => by simp [integralRows_q s, hQ]) (fun j => by simpa using hq j) i
  have hcount :
      (univ.filter fun j => (Fin.append (integralRows s) R j).q ≠ 1).card ≤ 5*n := by
    have he (i : {i : Fin (s.B.card+s.aux.m+m) // (Fin.append (integralRows s) R i).q ≠ 1}) :
        s.B.card+s.aux.m ≤ i.val.val := by
      obtain ⟨j,hj⟩ := finSumFinEquiv.surjective i.val
      cases j with
      | inl j =>
          exfalso
          apply i.property
          rw [← hj]
          simp [integralRows_q s]
      | inr j => rw [← hj]; simp
    let e : {i : Fin (s.B.card+s.aux.m+m) // (Fin.append (integralRows s) R i).q ≠ 1} → Fin m :=
      fun i => ⟨i.val.val-(s.B.card+s.aux.m), by have := i.val.isLt; have := he i; omega⟩
    have hinj : Function.Injective e := by
      intro a b hab
      have hab' := congrArg Fin.val hab
      change a.val.val - (s.B.card+s.aux.m) = b.val.val - (s.B.card+s.aux.m) at hab'
      exact Subtype.ext (Fin.ext (by have := he a; have := he b; omega))
    have hb := Fintype.card_le_of_injective e hinj
    have hcards :
        Fintype.card {i : Fin (s.B.card+s.aux.m+m) //
          (Fin.append (integralRows s) R i).q ≠ 1} =
        (univ.filter fun j => (Fin.append (integralRows s) R j).q ≠ 1).card := by
      rw [Fintype.card_subtype]
    rw [← hcards]
    simpa using hb.trans (show Fintype.card (Fin m) ≤ 5*n by simp; omega)
  exact Height.comparison (n := n) (x := X) (Q := n^25) s.b
    (Fin.append (integralRows s) R) (1/(n:ℝ)^12)
    hn s.dimPos hQ hM hr.scale hr.dim (room_length hr) (room_power hr (by decide : 25 ≤ 32))
    (error_pos hr) (error_le_one hr) hμ hqr hcount
    (fun a ha => hf a (ha.trans (joint_cutoff _ hr hc)))

end
end Height.Work11
