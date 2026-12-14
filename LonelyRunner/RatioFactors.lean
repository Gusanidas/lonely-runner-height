module

public import LonelyRunner.DivisorStripping
public import Mathlib.Data.Nat.Factorization.Basic

@[expose] public section

namespace LonelyRunner

open Finset

/-- The oriented prime-power part remaining in the numerator after division. -/
def ratioPart (S : Finset ℕ) (a b : ℕ → ℕ) := ∏ p ∈ S, p^(a p-b p)

theorem ratioPart_pos (S : Finset ℕ) (a b : ℕ → ℕ) (hS : ∀ p ∈ S, 0 < p) :
    0 < ratioPart S a b := Finset.prod_pos fun p hp => pow_pos (hS p hp) _

/-- Each prime in a residual coordinate lies in the support used to form it. -/
theorem ratioPart_rough {P : ℕ} (S : Finset ℕ) (a b : ℕ → ℕ) (hS : ∀ p ∈ S,p.Prime ∧ P < p) :
    ∀ q ∈ (ratioPart S a b).primeFactors,P < q := by
  intro q hq
  have H := Nat.mem_primeFactors.mp hq
  obtain ⟨p,hp,hd⟩ := (H.1.prime.dvd_finsetProd_iff _).mp H.2.1
  have hqp : q ∣ p := H.1.dvd_of_dvd_pow hd
  have h := (Nat.dvd_prime (hS p hp).1).mp hqp
  exact h.elim (fun h => (H.1.ne_one h).elim) (fun h => h ▸ (hS p hp).2)

/-- The reduced numerator is the product of the positive differences of prime valuations. -/
theorem reduced_numerator {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (S : Finset ℕ) (hS : u.primeFactors ⊆ S) :
    u/(u.gcd v) = ratioPart S u.factorization v.factorization := by
  let n := u/(u.gcd v)
  have hn : 0 < n := Nat.div_pos (Nat.le_of_dvd hu (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ hu)
  have hsub : n.primeFactors ⊆ S := (Nat.primeFactors_mono (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)) hu.ne').trans hS
  have hval (p : ℕ) : n.factorization p = u.factorization p-v.factorization p := by
    dsimp [n]; rw [Nat.factorization_div (Nat.gcd_dvd_left _ _),Finsupp.tsub_apply,Nat.factorization_gcd hu.ne' hv.ne']
    change _ - min _ _ = _; omega
  calc
    _ = ∏ p ∈ n.primeFactors,p^(n.factorization p) := Nat.prod_primeFactors_pow_factorization hn.ne'
    _ = ∏ p ∈ S,p^(n.factorization p) := Finset.prod_subset hsub (fun p _ h =>
      by have H : n.factorization p = 0 := Finsupp.notMem_support_iff.mp h; rw [H,pow_zero])
    _ = _ := Finset.prod_congr rfl fun p _ => congrArg (p ^ ·) (hval p)

/-- A reference hit at either endpoint prevents cancellation between the two residual factors. -/
theorem good_ratioPart (S : Finset ℕ) (a b k : ℕ → ℕ) (hgood : ∀ p ∈ S, a p=k p ∨ b p=k p) :
    ratioPart S a b = ratioPart S a k*ratioPart S k b := by
  unfold ratioPart; rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl; intro p hp
  rw [← pow_add]; congr 1; rcases hgood p hp with h|h <;> omega

/-- R3's numerator identity on a good edge, with the small, fixed, and unfixed prime factors explicit. -/
theorem good_edge_numerator {u v : ℕ} (hu : 0 < u) (hv : 0 < v) (small fixed active : Finset ℕ)
    (cover : u.primeFactors ⊆ small ∪ fixed ∪ active) (hs : Disjoint small fixed) (ha : Disjoint (small ∪ fixed) active)
    (k : ℕ → ℕ) (hit : ∀ p ∈ active,u.factorization p=k p ∨ v.factorization p=k p) :
    u/(u.gcd v) = ratioPart small u.factorization v.factorization*ratioPart fixed u.factorization v.factorization*
      (ratioPart active u.factorization k*ratioPart active k v.factorization) := by
  rw [reduced_numerator hu hv _ cover,← good_ratioPart _ _ _ _ hit]
  unfold ratioPart; rw [Finset.prod_union ha,Finset.prod_union hs]

/-- Multiplication of two fractions multiplies their heights by at most the product of their individual heights. -/
theorem ratioHeight_mul {a b c d : ℕ} (ha : 0 < a) (hc : 0 < c) :
    ratioHeight (a*c) (b*d) ≤ ratioHeight a b*ratioHeight c d := by
  let g := a.gcd b
  let h := c.gcd d
  have H (x y : ℕ) (hx : x ∣ y) : y=x*(y/x) := (Nat.mul_div_cancel' hx).symm
  have h1 : a*c=(g*h)*((a/g)*(c/h)) := by
    calc
      _ = (g*(a/g))*(h*(c/h)) := congrArg₂ (·*·) (H _ _ (Nat.gcd_dvd_left a b)) (H _ _ (Nat.gcd_dvd_left c d))
      _ = _ := by ring
  have h2 : b*d=(g*h)*((b/g)*(d/h)) := by
    calc
      _ = (g*(b/g))*(h*(d/h)) := congrArg₂ (·*·) (H _ _ (Nat.gcd_dvd_right a b)) (H _ _ (Nat.gcd_dvd_right c d))
      _ = _ := by ring
  rw [h1,h2,ratioHeight_cancel (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ ha) (Nat.gcd_pos_of_pos_left _ hc))]
  exact (ratioHeight_le _ _).trans (max_le
    (Nat.mul_le_mul (le_max_left _ _) (le_max_left _ _)) (Nat.mul_le_mul (le_max_right _ _) (le_max_right _ _)))

end LonelyRunner
