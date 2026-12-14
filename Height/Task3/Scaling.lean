module

public import Height.Design
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! Scaling a design on the closed orthant. -/
public section
noncomputable section
namespace Height.Work3
open Finset Real Filter Topology

variable {n m r : ℕ} {γ : ℝ} {B : Matrix (Fin r) (Fin m) ℤ}

private def weight (B : Matrix (Fin r) (Fin m) ℤ) (x : Fin m → ℝ) (i : Fin r) (j : Fin m) :=
  (B i j : ℝ)^2 * exp (x j)

private def mass (B : Matrix (Fin r) (Fin m) ℤ) (x : Fin m → ℝ) (i : Fin r) :=
  ∑ j, weight B x i j

private def cost (B : Matrix (Fin r) (Fin m) ℤ) (t : ℝ) (x : Fin m → ℝ) :=
  (∑ i, log (mass B x i)) - t * ∑ j, x j

private lemma exp_le_mass (x : Fin m → ℝ) {i : Fin r} {j : Fin m} (h : B i j ≠ 0) :
    exp (x j) ≤ mass B x i := by
  have ha : 1 ≤ |(B i j : ℝ)| := by exact_mod_cast Int.one_le_abs h
  have hb : 1 ≤ (B i j : ℝ)^2 := by nlinarith [sq_abs (B i j : ℝ)]
  exact (le_mul_of_one_le_left (exp_pos _).le hb).trans
    (single_le_sum (f := weight B x i) (by intros; unfold weight; positivity) (mem_univ j))

private lemma mass_pos (D : Design n γ B) (x : Fin m → ℝ) (i : Fin r) : 0 < mass B x i := by
  obtain ⟨j, hj⟩ := card_pos.mp (show 0 < (univ.filter fun j => B i j ≠ 0).card by
    rw [D.rows]; decide)
  exact (exp_pos _).trans_le (exp_le_mass x (mem_filter.mp hj).2)

private lemma coercive (D : Design n γ B) {t : ℝ} (ht : 6*t = γ*n/12)
    (x : Fin m → ℝ) (hx : 0 ≤ x) : t * ∑ j, x j ≤ cost B t x := by
  have h : 6*t * ∑ j, x j ≤ 3 * ∑ i, log (mass B x i) := by
    rw [mul_sum, mul_sum]
    calc
      _ ≤ ∑ j, ∑ i, if B i j ≠ 0 then x j else 0 := by
        refine sum_le_sum fun j _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, ht]
        exact mul_le_mul_of_nonneg_right (D.columns j) (hx j)
      _ ≤ _ := by
        rw [sum_comm]
        refine sum_le_sum fun i _ => ?_
        rw [← sum_filter]
        calc
          _ ≤ ∑ _j ∈ univ.filter (fun j => B i j ≠ 0), log (mass B x i) := by
            refine sum_le_sum fun j hj => ?_
            simpa using log_le_log (exp_pos _) (exp_le_mass x (mem_filter.mp hj).2)
          _ = _ := by rw [sum_const, D.rows, nsmul_eq_mul]; norm_num
  unfold cost
  linarith

private lemma minimum (D : Design n γ B) {t : ℝ} (ht : 6*t = γ*n/12) (hp : 0 < t) :
    ∃ x, 0 ≤ x ∧ ∀ y, 0 ≤ y → cost B t x ≤ cost B t y := by
  have hc : Continuous (cost B t) := by
    have hm (i : Fin r) : Continuous fun x => mass B x i :=
      continuous_finsetSum (f := fun j x => weight B x i j) univ fun j _ =>
        continuous_const.mul (continuous_apply j).rexp
    have hl := continuous_finsetSum (f := fun i x => log (mass B x i)) univ
      fun i _ => (hm i).log fun x => (mass_pos D x i).ne'
    have hs := continuous_finsetSum (f := fun j (x : Fin m → ℝ) => x j) univ
      fun j _ => continuous_apply j
    exact hl.sub (continuous_const.mul hs)
  let z : Fin m → ℝ := fun _ => cost B t 0 / t
  have hz : (0 : Fin m → ℝ) ∈ Set.Icc 0 z := by
    refine ⟨le_rfl, fun j => div_nonneg ?_ hp.le⟩
    simpa using coercive D ht 0 le_rfl
  obtain ⟨x, hx, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, hz⟩ hc.continuousOn
  refine ⟨x, hx.1, fun y hy => ?_⟩
  rcases le_total (cost B t 0) (cost B t y) with h|h
  · exact (hmin hz).trans h
  apply hmin
  refine ⟨hy, fun j => (le_div_iff₀ hp).2 ?_⟩
  rw [mul_comm]
  exact (mul_le_mul_of_nonneg_left (single_le_sum (f := y) (fun k _ => hy k) (mem_univ j))
    hp.le).trans ((coercive D ht y hy).trans h)

private lemma column_mass (D : Design n γ B) (t : ℝ) (x : Fin m → ℝ)
    (hx : 0 ≤ x) (hmin : ∀ y, 0 ≤ y → cost B t x ≤ cost B t y) (j : Fin m) :
    t ≤ ∑ i, weight B x i j / mass B x i := by
  let y : ℝ → Fin m → ℝ := fun u k => x k + u * (if k = j then 1 else 0)
  have h0 : y 0 = x := by ext; simp [y]
  have dy (k : Fin m) : HasDerivAt (fun u => y u k) (if k = j then 1 else 0) 0 := by
    simpa [y] using (((hasDerivAt_id' (0 : ℝ)).mul_const (if k = j then 1 else 0 : ℝ)).const_add (x k))
  have dm (i : Fin r) : HasDerivAt (fun u => mass B (y u) i) (weight B x i j) 0 := by
    have dh := HasDerivAt.fun_sum (u := univ) (fun k _ =>
      (dy k).exp.const_mul ((B i k : ℝ)^2))
    simpa [h0, mass, weight, mul_ite] using dh
  have dl (i : Fin r) : HasDerivAt (fun u => log (mass B (y u) i))
      (weight B x i j / mass B x i) 0 := by
    simpa only [h0] using (dm i).log (mass_pos D (y 0) i).ne'
  have ds : HasDerivAt (fun u => ∑ k, y u k) 1 0 := by
    simpa using HasDerivAt.fun_sum (u := univ) (fun k _ => dy k)
  have dc : HasDerivAt (fun u => cost B t (y u))
      ((∑ i, weight B x i j / mass B x i) - t) 0 := by
    simpa only [cost, mul_one] using
      (HasDerivAt.fun_sum (u := univ) fun i _ => dl i).fun_sub (ds.const_mul t)
  apply sub_nonneg.mp
  apply ge_of_tendsto dc.tendsto_slope_zero_right
  filter_upwards [self_mem_nhdsWithin] with u hu
  have hu' : 0 < u := hu
  rw [smul_eq_mul, zero_add, h0]
  refine mul_nonneg (inv_nonneg.mpr hu'.le) (sub_nonneg.mpr (hmin _ fun k => ?_))
  exact add_nonneg (hx k) (mul_nonneg hu'.le (by split <;> norm_num))

open Matrix

/-- Row scaling preserves the support inclusion. Its squared coefficients are precisely
the derivatives of the row logarithms. -/
theorem scaleDesign (D : Design n γ B) {t : ℝ} (ht : 6*t = γ*n/12) (hp : 0 < t) :
    ∃ A : Matrix (Fin r) (Fin m) ℝ,
      A.rank ≤ (B.map (fun z => (z : ℝ))).rank ∧
      (∀ i j, B i j = 0 → A i j = 0) ∧ (∀ i, ∑ j, (A i j)^2 = 1) ∧
      ∀ j, t ≤ ∑ i, (A i j)^2 := by
  obtain ⟨x, hx, hmin⟩ := minimum D ht hp
  let L := diagonal fun i => (√(mass B x i))⁻¹
  let R := diagonal fun j => √(exp (x j))
  let A := L * B.map (fun z => (z : ℝ)) * R
  have he (i j) : (A i j)^2 = weight B x i j / mass B x i := by
    simp only [A, L, R, mul_diagonal, diagonal_mul, map_apply, mul_pow, inv_pow,
      sq_sqrt (mass_pos D x i).le, sq_sqrt (exp_pos _).le, weight, div_eq_mul_inv]
    ring
  refine ⟨A, (rank_mul_le_left _ _).trans (rank_mul_le_right _ _), ?_, ?_, ?_⟩
  · intro i j hij
    simp [A, L, R, hij]
  · intro i
    simp only [he, div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ (mass_pos D x i).ne'
  · intro j
    simp only [he]
    exact column_mass D t x hx hmin j

end Height.Work3
