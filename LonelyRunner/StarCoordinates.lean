module

public import LonelyRunner.PrimePartition

@[expose] public section

open Finset
open scoped Classical
namespace LonelyRunner

def smallRatio (V : Finset ℕ) (u v : ℕ) : ℕ × ℕ :=
  (ratioPart (smallSpeedPrimes V) u.factorization v.factorization,
   ratioPart (smallSpeedPrimes V) v.factorization u.factorization)

noncomputable def roughFraction (V L R : Finset ℕ) (k : ℕ → ℕ) (v : ℕ) : ℕ × ℕ :=
  (ratioPart (activeSpeedPrimes V L R) v.factorization k,ratioPart (activeSpeedPrimes V L R) k v.factorization)

theorem speedPrimes_prime {V : Finset ℕ} {p : ℕ} (h : p ∈ speedPrimes V) : p.Prime := by
  obtain ⟨_,_,hm⟩ := Finset.mem_biUnion.mp h; exact (Nat.mem_primeFactors.mp hm).1

theorem smallRatio_properties (V : Finset ℕ) (u v : ℕ) :
    let a := smallRatio V u v
    0 < a.1 ∧ 0 < a.2 ∧ a.1.Coprime a.2 ∧
      (∀ p ∈ a.1.primeFactors,p ≤ 1270) ∧ (∀ p ∈ a.2.primeFactors,p ≤ 1270) := by
  let S := smallSpeedPrimes V
  have hp (p : ℕ) (h : p ∈ S) := speedPrimes_prime (Finset.mem_filter.mp h).1
  have hsmall (a b : ℕ → ℕ) (p : ℕ) (hm : p ∈ (ratioPart S a b).primeFactors) : p ≤ 1270 := by
    obtain ⟨hprime,hd,_⟩ := Nat.mem_primeFactors.mp hm
    obtain ⟨q,hq,hdq⟩ := (hprime.prime.dvd_finsetProd_iff _).mp hd
    have H := (Nat.dvd_prime (hp q hq)).mp (hprime.dvd_of_dvd_pow hdq)
    exact H.elim (fun h => (hprime.ne_one h).elim) (fun h => h ▸ (Finset.mem_filter.mp hq).2)
  exact ⟨ratioPart_pos S _ _ (fun p h => (hp p h).pos),ratioPart_pos S _ _ (fun p h => (hp p h).pos),
    ratioPart_coprime S _ _ hp,hsmall _ _,hsmall _ _⟩

/-- Each rough coordinate is either one or larger than the prime cutoff. -/
theorem roughFraction_properties (V L R : Finset ℕ) (k : ℕ → ℕ) (v : ℕ) :
    let z := roughFraction V L R k v
    0 < z.1 ∧ 0 < z.2 ∧ (z.1=1 ∨ 1270 < z.1) ∧ (z.2=1 ∨ 1270 < z.2) := by
  let A := activeSpeedPrimes V L R
  have hp (p : ℕ) (hm : p ∈ A) := activeSpeedPrimes_mem hm
  have H (a b : ℕ → ℕ) : ratioPart A a b=1 ∨ 1270 < ratioPart A a b := by
    by_cases h : ratioPart A a b=1
    · exact .inl h
    · let n := ratioPart A a b
      have hn : 0 < n := ratioPart_pos A a b (fun p h => (hp p h).1.pos)
      have hr := ratioPart_rough A a b (fun p h => ⟨(hp p h).1,(hp p h).2.1⟩) n.minFac
        (Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime h,Nat.minFac_dvd _,hn.ne'⟩)
      exact .inr (hr.trans_le (Nat.minFac_le hn))
  exact ⟨ratioPart_pos A _ _ (fun p h => (hp p h).1.pos),ratioPart_pos A _ _ (fun p h => (hp p h).1.pos),H _ _,H _ _⟩

theorem quotientHeight_inverse (x y : ℕ × ℕ) : quotientHeight x.swap y.swap=quotientHeight x y := by
  unfold quotientHeight ratioHeight
  simp only [Prod.fst_swap,Prod.snd_swap]
  rw [mul_comm x.2 y.1,mul_comm y.2 x.1,Nat.gcd_comm (y.1*x.2) (x.1*y.2),max_comm]

/-- At a common center the height of two small-prime parts depends only on their edge ratios. -/
theorem small_part_star_height (V : Finset ℕ) (z u v : ℕ) :
    ratioHeight (primePart (smallSpeedPrimes V) u) (primePart (smallSpeedPrimes V) v) =
    quotientHeight (smallRatio V z u) (smallRatio V z v) := by
  let S := smallSpeedPrimes V
  have hp (p : ℕ) (hm : p ∈ S) := (speedPrimes_prime (Finset.mem_filter.mp hm).1).pos
  have h₁ := ratioPart_cross S z u; have h₂ := ratioPart_cross S z v
  have H := common_center_small_height (primePart_pos S v hp) (primePart_pos S z hp)
    (ratioPart_pos S z.factorization u.factorization hp) (ratioPart_pos S v.factorization z.factorization hp) h₁ h₂
  exact H.trans (quotientHeight_inverse (smallRatio V z u) (smallRatio V z v))

/-- Original separation passes to the two actual rough neighbors in a row or column. -/
theorem star_coordinate_separation {V L R : Finset ℕ} (k : ℕ → ℕ) {z u v b : ℕ} (hb : b ≤ 109)
    (hu : u ∈ V) (hv : v ∈ V) (hv0 : 0 < v) (hu0 : 0 < u)
    (hf : primePart (fixedSpeedPrimes V L R) u=primePart (fixedSpeedPrimes V L R) v)
    (hsep : 2^109 < ratioHeight u v) (hclass : quotientHeight (smallRatio V z u) (smallRatio V z v) ≤ 2^b) :
    2^(109-b) < quotientHeight (roughFraction V L R k u) (roughFraction V L R k v) := by
  let S := smallSpeedPrimes V; let F := fixedSpeedPrimes V L R; let A := activeSpeedPrimes V L R
  have hs (p : ℕ) (hm : p ∈ S) := (speedPrimes_prime (Finset.mem_filter.mp hm).1).pos
  have hF (p : ℕ) (hm : p ∈ F) := (largeSpeedPrimes_mem (Finset.mem_filter.mp hm).1).1.pos
  have hA (p : ℕ) (hm : p ∈ A) := (activeSpeedPrimes_mem hm).1.pos
  obtain ⟨cover,hd,hd'⟩ := speed_partition V L R
  have h₁ := reconstruct_vertex S F A k hu0 (cover u hu) hd hd'
  have h₂ := reconstruct_vertex S F A k hv0 (cover v hv) hd hd'
  change primePart F u=primePart F v at hf
  rw [hf] at h₁
  have hK := Nat.mul_pos (primePart_pos F v hF) (Finset.prod_pos (fun p (h : p ∈ A) => pow_pos (hA p h) (k p)))
  have H := full_height_le_parts hv0 (primePart_pos S u hs) (primePart_pos S v hs)
    (ratioPart_pos A u.factorization k hA) (ratioPart_pos A k u.factorization hA)
    (ratioPart_pos A v.factorization k hA) (ratioPart_pos A k v.factorization hA) hK h₁ h₂
  exact star_remaining_height hb hsep ((small_part_star_height V z u v).le.trans hclass) H

end LonelyRunner
