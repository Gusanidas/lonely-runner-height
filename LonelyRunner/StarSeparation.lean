module

public import LonelyRunner.StarStopping
public import Mathlib.Data.Nat.GCD.BigOperators

@[expose] public section

namespace LonelyRunner

open Finset

def primePart (S : Finset ℕ) (n : ℕ) := ∏ p ∈ S,p^(n.factorization p)

theorem primePart_pos (S : Finset ℕ) (n : ℕ) (hS : ∀ p ∈ S,0 < p) : 0 < primePart S n :=
  Finset.prod_pos (fun p hp => pow_pos (hS p hp) _)

/-- Cross multiplication preserves the height of a positive fraction. -/
theorem ratioHeight_cross {a b c d : ℕ} (hb : 0 < b) (hd : 0 < d) (h : a*d=b*c) :
    ratioHeight a b=ratioHeight c d := by
  calc
    _ = ratioHeight (d*a) (d*b) := (ratioHeight_cancel hd a b).symm
    _ = ratioHeight (b*c) (b*d) := by rw [mul_comm d a,h,mul_comm d b]
    _ = _ := ratioHeight_cancel hb _ _

theorem ratioPart_coprime (S : Finset ℕ) (a b : ℕ → ℕ) (hp : ∀ p ∈ S,p.Prime) :
    (ratioPart S a b).Coprime (ratioPart S b a) := by
  unfold ratioPart
  apply Nat.coprime_prod_left_iff.mpr; intro p h₁
  apply Nat.coprime_prod_right_iff.mpr; intro q h₂
  by_cases h : p=q
  · subst q; rcases le_total (a p) (b p) with hl|hr
    · simp [Nat.sub_eq_zero_of_le hl]
    · simp [Nat.sub_eq_zero_of_le hr]
  · exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (hp _ h₁) (hp _ h₂)).mpr h)

theorem ratioPart_cross (S : Finset ℕ) (u v : ℕ) :
    ratioPart S u.factorization v.factorization*primePart S v =
      ratioPart S v.factorization u.factorization*primePart S u := by
  unfold ratioPart primePart
  rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro p _
  rw [← pow_add,← pow_add]; congr 1; omega

/-- After dividing by a common large-prime reference, clearing the residual denominator
recovers the original vertex, including its fixed and small factors. -/
theorem reconstruct_vertex (small fixed active : Finset ℕ) (k : ℕ → ℕ) {u : ℕ} (hu : 0 < u)
    (cover : u.primeFactors ⊆ small ∪ fixed ∪ active) (hs : Disjoint small fixed) (ha : Disjoint (small ∪ fixed) active) :
    u*ratioPart active k u.factorization =
      (primePart fixed u*(∏ p ∈ active,p^(k p)))*primePart small u*ratioPart active u.factorization k := by
  have H := (Nat.prod_primeFactors_pow_factorization hu.ne').trans (Finset.prod_subset
    (f := fun p : ℕ => p^u.factorization p) cover fun p _ h =>
    by have hval : u.factorization p=0 := Finsupp.notMem_support_iff.mp h; rw [hval,pow_zero])
  rw [Finset.prod_union ha,Finset.prod_union hs] at H
  have J : primePart active u*ratioPart active k u.factorization =
      (∏ p ∈ active,p^k p)*ratioPart active u.factorization k := by
    unfold primePart ratioPart; rw [← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl; intro p _
    rw [← pow_add,← pow_add]; congr 1; omega
  calc
    _ = primePart small u*primePart fixed u*(primePart active u*ratioPart active k u.factorization) := by
      conv_lhs => lhs; rw [H]
      unfold primePart; ring
    _ = _ := by rw [J]; ring

/-- Separation transfers to the rough fractions for two vertices in one star with equal fixed factors. -/
theorem full_height_le_parts {u v s t c d f g K : ℕ} (hv : 0 < v) (hs : 0 < s) (ht : 0 < t)
    (hc : 0 < c) (hd : 0 < d) (hf : 0 < f) (hg : 0 < g) (hK : 0 < K)
    (h₁ : u*d=K*s*c) (h₂ : v*g=K*t*f) :
    ratioHeight u v ≤ ratioHeight s t*quotientHeight (c,d) (f,g) := by
  have he : u*(t*(f*d))=v*(s*(c*g)) := by
    apply (Nat.eq_of_mul_eq_mul_left hK)
    calc
      _ = (u*d)*(K*t*f) := by ring
      _ = (K*s*c)*(v*g) := by rw [h₁,h₂]
      _ = _ := by ring
  exact (ratioHeight_cross hv (Nat.mul_pos ht (Nat.mul_pos hf hd)) he).le.trans (ratioHeight_mul hs (Nat.mul_pos hc hg))

/-- The oriented small ratios in one row or column give the height of the neighbors' small parts. -/
theorem common_center_small_height {s t x a b c d : ℕ} (ht : 0 < t) (hx : 0 < x)
    (ha : 0 < a) (hd : 0 < d) (h₁ : a*s=b*x) (h₂ : c*t=d*x) :
    ratioHeight s t = quotientHeight (b,a) (d,c) := by
  apply ratioHeight_cross ht (Nat.mul_pos hd ha)
  change s*(d*a)=t*(b*c)
  apply Nat.eq_of_mul_eq_mul_left hx
  calc
    _ = (x*b)*(d*x) := by linear_combination x*d*h₁
    _ = _ := by rw [← h₂]; ring

end LonelyRunner
