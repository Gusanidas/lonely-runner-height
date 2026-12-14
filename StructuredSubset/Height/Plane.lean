module

public import StructuredSubset.FinitePlane

@[expose] public section

/-! The sharp finite count in the proof of Lemma 4.3.

Use a minimal determining subset of the avoiding points. Below the degree
threshold the complementary points are determining too, by summing the
product of two test polynomials times the affine blocker over the plane.
This gives twice the interpolation bound without a graded duality library. -/

namespace StructuredSubset.FinitePlane

open Finset MvPolynomial
variable {p : ℕ} [Fact p.Prime] {k : ℕ}

private theorem sum_eval_zero (G : MvPolynomial (Fin 2) (ZMod p))
    (h : (phi _ G).natDegree < 2 * p - 2) :
    ∑ z : ZMod p × ZMod p, eval ![z.1,z.2] G = 0 := by
  classical
  simp_rw [eval_eq']
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro m hm
  have hc := mem_support_iff.mp hm
  rw [← phi_coeff] at hc
  have hdeg : m 0 + m 1 < 2 * p - 2 :=
    lt_of_le_of_lt (Polynomial.le_natDegree_of_ne_zero
      (fun he => hc (by rw [he]; simp))) h
  rw [← Finset.mul_sum, Fintype.sum_prod_type]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  rcases show m 0 < p - 1 ∨ m 1 < p - 1 by omega with ha | hb
  · rw [FiniteField.sum_pow_lt_card_sub_one (ZMod p) (m 0) (by rwa [ZMod.card]), zero_mul, mul_zero]
  · rw [FiniteField.sum_pow_lt_card_sub_one (ZMod p) (m 1) (by rwa [ZMod.card]), mul_zero, mul_zero]

private noncomputable def blocker (a b : Fin k → ZMod p) (E : Fin k → Finset (ZMod p)) :=
  ∏ i, ∏ e ∈ E i, (C (a i) * X (0 : Fin 2) + C (b i) * X 1 - C e)

private lemma blocker_ne (a b : Fin k → ZMod p) (E : Fin k → Finset (ZMod p))
    (z : ZMod p × ZMod p) :
    eval ![z.1,z.2] (blocker a b E) ≠ 0 ↔ z ∈ avoiding a b E := by
  simp only [blocker, map_prod, map_sub, map_add, map_mul, eval_C, eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, Finset.prod_ne_zero_iff, sub_ne_zero,
    avoiding, mem_filter, mem_univ, true_and]
  simp

private lemma blocker_degree (a b : Fin k → ZMod p) (E : Fin k → Finset (ZMod p)) :
    (phi _ (blocker a b E)).natDegree ≤ ∑ i, (E i).card := by
  simp only [blocker, map_prod, phi_linear]
  refine (Polynomial.natDegree_prod_le _ _).trans (sum_le_sum fun i _ => ?_)
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc
    _ ≤ ∑ _e ∈ E i, (1 : ℕ) := sum_le_sum fun e _ => by
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · exact (Polynomial.natDegree_C_mul_le _ _).trans (le_of_eq Polynomial.natDegree_X)
      · simp
    _ = _ := by simp

private def Determines (l : ℕ) (A : Finset (ZMod p × ZMod p)) : Prop :=
  ∀ Q : MvPolynomial (Fin 2) (ZMod p), Q ≠ 0 → (phi _ Q).natDegree ≤ l →
    (∀ z ∈ A, eval ![z.1,z.2] Q = 0) → False

private lemma size_of_determines {l : ℕ} {A : Finset (ZMod p × ZMod p)}
    (h : Determines l A) : (l+2).choose 2 ≤ A.card := by
  by_contra! hlt
  obtain ⟨Q,hQ,hdeg,hvan⟩ := exists_poly A l hlt
  exact h Q hQ hdeg hvan

set_option maxHeartbeats 500000 in
private lemma double_count (a b : Fin k → ZMod p) (E : Fin k → Finset (ZMod p)) (l : ℕ)
    (hdet : Determines l (avoiding a b E))
    (hd : (∑ i, (E i).card) + 2*l < 2*p-2) :
    (l+1)*(l+2) ≤ (avoiding a b E).card := by
  classical
  let S := avoiding a b E
  let family := S.powerset.filter (Determines l)
  obtain ⟨A, ha, hmin⟩ := Finset.exists_min_image family Finset.card
    ⟨S, mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _), hdet⟩⟩
  obtain ⟨hs, hA⟩ := mem_filter.mp ha
  have hsub := mem_powerset.mp hs
  have hcomp : Determines l (S \ A) := by
    intro Q hQ hq hvan
    obtain ⟨z,hz,hqz⟩ : ∃ z ∈ S, eval ![z.1,z.2] Q ≠ 0 := by
      by_contra! hall
      exact hdet Q hQ hq hall
    have hzA : z ∈ A := by
      by_contra ho
      exact hqz (hvan z (mem_sdiff.mpr ⟨hz,ho⟩))
    have he : ¬ Determines l (A.erase z) := fun h =>
      (card_lt_card (erase_ssubset hzA)).not_ge
        (hmin _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans hsub), h⟩))
    unfold Determines at he
    push Not at he
    obtain ⟨R, hR, hr, hrv, _⟩ := he
    have hrz : eval ![z.1,z.2] R ≠ 0 := by
      intro hh
      apply hA R hR hr
      intro w hw
      by_cases hwz : w = z
      · exact hwz.symm ▸ hh
      · exact hrv w (mem_erase.mpr ⟨hwz,hw⟩)
    have hdeg : (phi _ (blocker a b E * (Q * R))).natDegree < 2*p-2 := by
      rw [map_mul, map_mul]
      exact lt_of_le_of_lt (Polynomial.natDegree_mul_le_of_le
        (blocker_degree a b E) (Polynomial.natDegree_mul_le_of_le hq hr)) (by omega)
    have hsum := sum_eval_zero (blocker a b E * (Q * R)) hdeg
    rw [Finset.sum_eq_single z] at hsum
    · rw [map_mul, map_mul] at hsum
      exact (mul_ne_zero ((blocker_ne a b E z).mpr hz) (mul_ne_zero hqz hrz)) hsum
    · intro w _ hwz
      rw [map_mul, map_mul]
      by_cases hw : w ∈ S
      · by_cases hwA : w ∈ A
        · rw [hrv w (mem_erase.mpr ⟨hwz,hwA⟩), mul_zero, mul_zero]
        · rw [hvan w (mem_sdiff.mpr ⟨hw,hwA⟩), zero_mul, mul_zero]
      · rw [not_ne_iff.mp (mt (blocker_ne a b E w).mp hw), zero_mul]
    · simp
  have hleft := size_of_determines hA
  have hright := size_of_determines hcomp
  rw [card_sdiff_of_subset hsub] at hright
  change _ ≤ S.card
  have hsize := card_le_card hsub
  have hchoose : (l+1)*(l+2) = 2*((l+2).choose 2) := by
    rw [Nat.choose_two_right, show l+2-1=l+1 by omega, mul_comm (l+2)]
    have : 2 ∣ (l+1)*(l+2) := by
      rcases Nat.even_or_odd (l+1) with ⟨r,hr⟩ | ⟨r,hr⟩
      · exact dvd_mul_of_dvd_left ⟨r, by omega⟩ _
      · exact dvd_mul_of_dvd_right ⟨r+1, by omega⟩ _
    exact (Nat.mul_div_cancel' this).symm
  omega

/-- The finite form of the strip estimate, including the boundary D+k+2l = 2p+1. -/
theorem strip_count (p : ℕ) [Fact p.Prime] (k : ℕ) (hk : k < p)
    (a b : Fin k → ZMod p)
    (hnz : ∀ i, a i ≠ 0 ∨ b i ≠ 0)
    (hpar : ∀ i j, i ≠ j → a i * b j - a j * b i ≠ 0)
    (E : Fin k → Finset (ZMod p)) (l : ℕ)
    (h1 : ∀ i, (E i).card + l < p)
    (h2 : (∑ i, (E i).card) + 2*l < 2*p-2)
    (h3 : (∑ i, (E i).card) + k + 2*l ≤ 2*p+1) :
    (l+1)*(l+2) ≤ (avoiding a b E).card := by
  obtain ⟨c, hc, hpar', heq⟩ := shear p k hk a b hnz hpar E
  rw [← heq]
  exact double_count c b E l (determines p k c b hc hpar' E l h1 (by omega) h3) h2

#print axioms strip_count
end StructuredSubset.FinitePlane
