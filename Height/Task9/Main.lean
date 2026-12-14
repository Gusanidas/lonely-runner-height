module

public import Height.Round3
public import Height.Task9.Split
public import Height.Task9.Avoidance

@[expose] public section

namespace Height.Work9

open Finset MeasureTheory Removal Schedule
open scoped Classical

noncomputable section

private lemma initial_cost {n Z D W : ℕ} {V : Speeds} (s : State n V)
    (haux : s.aux = Masks.empty s.d) (hn : n ≤ 2^Z) (hcard : s.B.card ≤ n) (hZ : 4 ≤ Z)
    (hD : D ≤ 2^(Z^3)) (hW : W ≤ 2^Z) (ha : ∀ i, size (s.a i) ≤ D*W) :
    s.cost ≤ 2^(Z^5) := by
  have hs : (∑ i, 2 * size (s.a i)) ≤ s.B.card * (2 * (D*W)) := by
    calc
      _ ≤ ∑ _ : ↥s.B, 2 * (D*W) := sum_le_sum fun i _ => Nat.mul_le_mul_left _ (ha i)
      _ = _ := by simp
  have hz2 : 3 ≤ Z^2 :=
    ((show 3 ≤ 4 by decide).trans hZ).trans (Nat.le_self_pow (by decide : 2 ≠ 0) Z)
  have hdegree : 1 + Z + Z^3 + Z + 1 ≤ Z^5 := by
    have hsmall : 2*Z+2 ≤ Z^3 := by
      calc
        _ ≤ 3*Z := by omega
        _ ≤ Z^2 * Z := Nat.mul_le_mul_right _ hz2
        _ = _ := by ring
    calc
      _ ≤ 2 * Z^3 := by omega
      _ ≤ Z^2 * Z^3 := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  rw [State.cost, haux]
  simp only [Masks.cost, Masks.empty]
  calc
    _ ≤ 1 + s.B.card * (2*(D*W)) := Nat.add_le_add_left hs _
    _ ≤ 1 + (2 * 2^Z * 2^(Z^3) * 2^Z) := by
      convert Nat.add_le_add_left
        (Nat.mul_le_mul (hcard.trans hn)
          (Nat.mul_le_mul_left 2 (Nat.mul_le_mul hD hW))) 1 using 1
      ring
    _ = 1 + 2^(1+Z+Z^3+Z) := by simp only [pow_add, pow_one]
    _ ≤ 2^(1+Z+Z^3+Z+1) := by
      rw [Nat.pow_succ 2 (1+Z+Z^3+Z), Nat.mul_two]
      exact Nat.add_le_add_right (Nat.succ_le_of_lt (by positivity)) _
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hdegree

theorem initial_state : InitialGoal := by
  intro U J K n V hU hJ hadm hKn hvalid B d M b v R _ hBV hdpos hd hM _ hrows hcover
  let X := scale K n
  let Z := Model.cap (beta J) J X
  let ρ : ℝ := 1 / (invRho U : ℝ)
  have hKX : K ≤ X := Nat.le_add_right _ _
  have hK : K ≤ n := (Nat.le_self_pow (by decide : 4 ≠ 0) K).trans hKn
  have hn : 3 ≤ n := (show 3 ≤ 2^32 by decide).trans (hadm.floor.trans hK)
  have hXZ : X ≤ Z := Nat.le_self_pow (by positivity : 128^(Model.dim (beta J) J + J + 1) ≠ 0) X
  have hZ : 4 ≤ Z := (show 4 ≤ 2^32 by decide).trans (hadm.floor.trans (hKX.trans hXZ))
  have hnZ : n ≤ 2^Z := by
    calc
      n ≤ 2*n := by omega
      _ ≤ 2^(Nat.clog 2 (2*n)) := Nat.le_pow_clog (by decide) _
      _ ≤ 2^Z := by
        apply Nat.pow_le_pow_right (by decide)
        apply le_trans _ hXZ
        unfold X scale
        omega
  have hρ : 0 < ρ := one_div_pos.mpr (Nat.cast_pos.mpr (rho_pos hU))
  have hrZ : invRho U ≤ Z := by
    apply le_trans _ (hadm.slack.trans (hKX.trans hXZ))
    rw [hJ, rounds]
    omega
  have hbudget : 1 ≤ ρ * (Z : ℝ) := by
    rw [show ρ = 1 / (invRho U : ℝ) from rfl, one_div_mul_eq_div,
      one_le_div (Nat.cast_pos.mpr (rho_pos hU))]
    exact_mod_cast hrZ
  have hBpos : Positive B := fun u hu => hvalid.1 u (hBV hu)
  have hVcard : V.card = n := by have := hvalid.2; omega
  have hBcard : B.card ≤ n := (card_le_card hBV).trans hVcard.le
  have hsplit (i : Fin B.card) :
      (R i).q ∣ M ∧ (R i).q ≤ 2^Z ∧ size (R i).a ≤ 2^Z ∧
      ((R i).q : ℤ) * ((1 : ℤ) * ((v i).val : ℤ)) = dot (R i).a b ∧
      (R i).forbid = Model.block (n+1) := by
    simpa only [one_mul] using hrows i
  obtain ⟨D, F, a, m, S, hD, hDM, hDsize, hFB, ha, hm, hS, hpairs, hset⟩ :=
    split (n := n) (M := M) (L := 1) (k := n) (P := Z) (W := 2^Z) (Q := 2^Z) (T := Z)
      (δ := ρ) b v R (by omega) (by decide) hBpos hBcard (by omega) (by omega)
      le_rfl hρ hbudget hsplit
  let E := (fun x : Torus d => (M/D) • x) ⁻¹' ordinary n a
  have hM' : 0 < M/D := Nat.div_pos (Nat.le_of_dvd (by omega : 0 < M) hDM) hD
  have hmass : volume.real E = volume.real (ordinary n a) :=
    (torus_dilation hM').measureReal_preimage (ordinary_measurable a).nullMeasurableSet
  have hupper : volume.real (E ∩ formalSet (M/D) S) ≤ ρ := by
    change volume.real (((fun x : Torus d => (M/D) • x) ⁻¹' ordinary n a) ∩ formalSet (M/D) S) ≤ ρ
    rw [← hset]
    have hρeq : 2 * Model.eta (beta J) = ρ := by rw [hJ]; exact rho_eq hU
    exact hcover.trans hρeq.le
  have hmov (i : Fin m) : 1 < (S i).q ∧ (S i).q ∣ M/D ∧ Translation.reduced (S i) ∧
      (S i).forbid = Model.block (n+1) :=
    ⟨(hS i).1, (hS i).2.1, (hS i).2.2.2.1, (hS i).2.2.2.2.2⟩
  have hsmall : volume.real (ordinary n a) < 1/(invXi U : ℝ) := by
    rw [← hmass]
    exact fixed_avoidance hU hn hM' hm S E
      ((ordinary_measurable a).preimage (torus_dilation hM').measurable)
      (ordinary_preimage_invariant a) hmov hpairs hupper
  have hF : F.Nonempty := by
    by_contra hf
    have he : ordinary n a = Set.univ := by
      ext x
      refine ⟨fun _ => Set.mem_univ _, fun _ i => ?_⟩
      exact (hf ⟨i.val, i.property⟩).elim
    rw [he, torus_mass] at hsmall
    have hξ : (1 : ℝ) ≤ invXi U := by exact_mod_cast xi_pos hU
    exact hsmall.not_ge (one_div_le_one_div_of_le (by norm_num) hξ |>.trans_eq (by norm_num))
  let s : State n V :=
    { d := d
      dimPos := hdpos
      b := b
      L := D
      pos := hD
      B := F
      nonempty := hF
      sub := hFB.trans hBV
      a := a
      nz := fun i => (ha i).1
      eqn := fun i => by simpa only [mul_one] using (ha i).2.2
      aux := Masks.empty d }
  refine ⟨s, ?_, rfl, ?_, ?_⟩
  · change d ≤ dimension J
    rwa [dim_eq] at hd
  · have hD' : D ≤ 2^(Z^3) := hDsize.trans_eq (by congr 1; ring)
    have hc := initial_cost (Z := Z) (D := D) (W := 2^Z) s rfl hnZ
      ((card_le_card hFB).trans hBcard) hZ hD' le_rfl (fun i => (ha i).2.1)
    exact hc.trans_eq (by unfold initial Z Model.cap X; rw [dim_eq])
  · have hstate : s.event = ordinary n a := by simp [State.event, s, Masks.empty, formalSet]
    rw [State.formal, hstate, ← xi_eq]
    exact hsmall.le

theorem result : Height.Task9 := ⟨split, initial_state⟩

end

end Height.Work9
