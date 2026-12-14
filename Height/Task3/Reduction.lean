module

public import Height.Task3.Formulas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Clearing denominators in the original equations. -/
@[expose] public section
namespace Height.Work3
open Finset Matrix

variable {n m r d T A : ℕ} {γ : ℝ} {B : Matrix (Fin r) (Fin m) ℤ}
  {C : Matrix (Fin r) (Fin d) ℤ} {S : Finset (Fin m)}

def rat {I J : Type} (M : Matrix I J ℤ) := M.map (Int.castRingHom ℚ)

lemma sum_bound {I : Type} {s : Finset I} {f : I → ℤ} {N : ℕ}
    (h : ∀ i ∈ s, (f i).natAbs ≤ N) : (∑ i ∈ s, f i).natAbs ≤ s.card * N :=
  (Int.natAbs_sum_le _ _).trans (sum_le_card_nsmul s _ N h)

namespace Chart

variable (p : Chart B C S A)

/-- Product of the three signed denominators in this equation. -/
def Q (i : Fin r) := ∏ j ∈ support B i, p.q j

def M : Matrix (Fin r) (Fin m) ℤ := Matrix.of fun i j =>
  B i j * ∏ k ∈ (support B i).erase j, p.q k

def E := p.M * p.W
def F := diagonal p.Q * C - p.M * p.old

theorem clear_eq : p.M * diagonal p.q = diagonal p.Q * B := by
  ext i j
  rw [mul_diagonal, diagonal_mul]
  by_cases h : j ∈ support B i
  · simp only [M, of_apply, mul_assoc, prod_erase_mul _ _ h, Q]
    exact mul_comm _ _
  · have hz : B i j = 0 := by simpa using h
    simp [M, hz]

theorem original {v : Fin m → ℤ} {b : Fin d → ℤ} (h : B *ᵥ v = C *ᵥ b) (j : Fin m) :
    p.q j * v j = (∑ l, p.old j l * b l) + ∑ k, p.W j k * v k.val := by
  have he : Solves B C (fun j => (v j : ℚ)) (fun l => (b l : ℚ)) := by
    intro i
    have hi : (∑ j, B i j * v j) = ∑ l, C i l * b l := congrFun h i
    dsimp only
    exact_mod_cast hi
  exact_mod_cast (p.valid j).2.2.2.2 _ _ he

theorem reduced {v : Fin m → ℤ} {b : Fin d → ℤ} (h : B *ᵥ v = C *ᵥ b) :
    p.E *ᵥ (fun k => v k.val) = p.F *ᵥ b := by
  have hv : diagonal p.q *ᵥ v = p.old *ᵥ b + p.W *ᵥ (fun k => v k.val) := by
    funext j
    rw [mulVec_diagonal]
    exact p.original h j
  rw [F, sub_mulVec, eq_sub_iff_add_eq, add_comm, E, ← mulVec_mulVec,
    ← mulVec_mulVec, ← mulVec_add, ← hv, mulVec_mulVec, p.clear_eq, ← mulVec_mulVec, h, mulVec_mulVec]

private lemma prod_bound (s : Finset (Fin m)) :
    (∏ j ∈ s, p.q j).natAbs ≤ A ^ s.card := by
  rw [Int.natAbs_prod]
  exact prod_le_pow_card _ _ _ fun j _ => (p.valid j).2.1

private lemma productBound (D : Design n γ B) (hB : ∀ i j, (B i j).natAbs ≤ T)
    {I : Type} (N : Matrix (Fin m) I ℤ) (hN : ∀ j k, (N j k).natAbs ≤ A) (i k) :
    ((p.M * N) i k).natAbs ≤ 3*T*A^3 := by
  rw [Matrix.mul_apply]
  have hs : (support B i).card = 3 := D.rows i
  rw [← sum_subset (f := fun j => p.M i j * N j k) (subset_univ (support B i))
    (by intro j _ hj; have hz : B i j = 0 := by simpa using hj
        simp [M, hz])]
  calc
    _ ≤ (support B i).card * (T*A^2*A) := by
      refine sum_bound fun j hj => ?_
      have hp := p.prod_bound ((support B i).erase j)
      rw [card_erase_of_mem hj, hs] at hp
      exact mul_bound (mul_bound (hB i j) hp) (hN j k)
    _ = _ := by rw [hs]; ring

theorem bounds (D : Design n γ B) (hB : ∀ i j, (B i j).natAbs ≤ T)
    (hC : ∀ i l, (C i l).natAbs ≤ T) :
    (∀ i k, (p.E i k).natAbs ≤ 4*T*A^3) ∧ ∀ i l, (p.F i l).natAbs ≤ 4*T*A^3 := by
  constructor
  · intro i k
    have he := p.productBound D hB p.W (fun j => (p.valid j).2.2.2.1) i k
    exact he.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
  · intro i l
    have he := p.productBound D hB p.old (fun j => (p.valid j).2.2.1) i l
    have hp := p.prod_bound (support B i)
    rw [show (support B i).card = 3 from D.rows i] at hp
    rw [F, Matrix.sub_apply, diagonal_mul]
    exact (Int.natAbs_sub_le _ _).trans
      ((Nat.add_le_add (mul_bound hp (hC i l)) he).trans_eq (by ring))

/-- Reconstruction at zero values of the old parameters. -/
noncomputable def lift : Matrix (Fin m) S ℚ :=
  diagonal (fun j => (p.q j : ℚ)⁻¹) * rat p.W

private lemma qnz (j) : (p.q j : ℚ) ≠ 0 := by exact_mod_cast (p.valid j).1

private lemma lift_apply (y : S → ℚ) (j) :
    (p.lift *ᵥ y) j = (p.q j : ℚ)⁻¹ * ∑ k, (p.W j k : ℚ) * y k := by
  rw [lift, ← mulVec_mulVec, mulVec_diagonal]
  rfl

theorem restrict_lift (y : S → ℚ) (j : S) : (p.lift *ᵥ y) j.val = y j := by
  rw [lift_apply]
  simp [(p.fixed j).1, (p.fixed j).2, ite_mul]

theorem lift_restrict (v : Fin m → ℚ) (hv : rat B *ᵥ v = 0) :
    p.lift *ᵥ (fun k => v k.val) = v := by
  have hh : Solves B C v 0 := by
    intro i
    simp only [Pi.zero_apply, mul_zero, sum_const_zero]
    exact congrFun hv i
  funext j
  have he := (p.valid j).2.2.2.2 v 0 hh
  simp only [Pi.zero_apply, mul_zero, sum_const_zero, zero_add] at he
  rw [lift_apply, ← he, inv_mul_cancel_left₀ (p.qnz j)]

theorem lift_kernel (y : S → ℚ) :
    rat p.E *ᵥ y = 0 ↔ rat B *ᵥ (p.lift *ᵥ y) = 0 := by
  let q := fun j => (p.q j : ℚ)
  let Q := fun i => (p.Q i : ℚ)
  have hQ (i) : Q i ≠ 0 := by
    have : p.Q i ≠ 0 := prod_ne_zero_iff.mpr fun j _ => (p.valid j).1
    unfold Q
    exact_mod_cast this
  have h1 : rat p.M * diagonal q = diagonal Q * rat B := by
    ext i j
    have hc := congrArg (fun H => H i j) p.clear_eq
    simp only [mul_diagonal, diagonal_mul] at hc ⊢
    change (p.M i j : ℚ) * (p.q j : ℚ) = (p.Q i : ℚ) * (B i j : ℚ)
    exact_mod_cast hc
  have h2 : diagonal q *ᵥ (p.lift *ᵥ y) = rat p.W *ᵥ y := by
    funext j
    rw [mulVec_diagonal, lift_apply, show q j = (p.q j : ℚ) from rfl,
      mul_inv_cancel_left₀ (p.qnz j)]
    rfl
  have h3 : rat p.E = rat p.M * rat p.W := Matrix.map_mul
  rw [h3, ← mulVec_mulVec, ← h2, mulVec_mulVec, h1, ← mulVec_mulVec]
  constructor
  · intro h
    funext i
    have hi := congrFun h i
    rw [mulVec_diagonal, Pi.zero_apply] at hi
    exact (mul_eq_zero.mp hi).resolve_left (hQ i)
  · intro h
    rw [h, mulVec_zero]

/-- For zero old parameters, restriction and reconstruction are inverse linear maps. -/
noncomputable def kernelEquiv :
    LinearMap.ker (rat p.E).mulVecLin ≃ₗ[ℚ] LinearMap.ker (rat B).mulVecLin where
  toFun y := ⟨p.lift *ᵥ y.val, LinearMap.mem_ker.mpr
    ((p.lift_kernel y.val).mp (LinearMap.mem_ker.mp y.property))⟩
  invFun v := ⟨fun k => v.val k.val, by
    have hv : rat B *ᵥ v.val = 0 := LinearMap.mem_ker.mp v.property
    apply LinearMap.mem_ker.mpr
    rw [mulVecLin_apply, p.lift_kernel, p.lift_restrict _ hv, hv]⟩
  left_inv y := Subtype.ext (funext (p.restrict_lift y.val))
  right_inv v := Subtype.ext (p.lift_restrict v.val (LinearMap.mem_ker.mp v.property))
  map_add' y z := Subtype.ext (mulVec_add p.lift y.val z.val)
  map_smul' a y := Subtype.ext (mulVec_smul p.lift a y.val)

theorem rankBudget {K : ℕ} (h : m ≤ (rat B).rank + K) :
    S.card ≤ (rat p.E).rank + K := by
  have hr := p.kernelEquiv.finrank_eq
  have hb := (rat B).mulVecLin.finrank_range_add_finrank_ker
  have he := (rat p.E).mulVecLin.finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_fin] at hb
  rw [Module.finrank_pi, Fintype.card_coe] at he
  unfold Matrix.rank at h ⊢
  omega

end Chart
end Height.Work3
