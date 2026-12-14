module

public import LonelyRunner.PrimeProducts
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Nat.Totient
public import Mathlib.Algebra.BigOperators.Field

@[expose] public section

open Finset

namespace LonelyRunner

private noncomputable def phiFactor (p : ℕ) : ℝ := ((p:ℝ)-1)⁻¹
private noncomputable def eulerTerm (p : ℕ) : ℝ := 1/((p:ℝ)*((p:ℝ)-1))

private theorem phiFactor_nonneg {p : ℕ} (h : p.Prime) : 0 ≤ phiFactor p := by
  have h' : (2:ℝ) ≤ p := by exact_mod_cast h.two_le
  unfold phiFactor; exact inv_nonneg.mpr (by linarith)

private theorem phiFactor_product (n : ℕ) (hn : 0 < n) :
    (n:ℝ)/n.totient = ∏ p ∈ n.primeFactors, (1+phiFactor p) := by
  have hφ := Nat.totient_pos.mpr hn
  have he := Nat.totient_mul_prod_primeFactors n
  have hfac (p : ℕ) (hp : p ∈ n.primeFactors) :
      (1+phiFactor p) * ((p-1:ℕ):ℝ) = p := by
    have H := (Nat.prime_of_mem_primeFactors hp).two_le
    have hpos : (1:ℝ) < p := by exact_mod_cast H
    unfold phiFactor; rw [Nat.cast_sub (by omega : 1 ≤ p),Nat.cast_one]; field_simp [sub_ne_zero.mpr hpos.ne']; ring
  have H := Finset.prod_congr rfl hfac
  rw [Finset.prod_mul_distrib,← Nat.cast_prod,← Nat.cast_prod] at H
  have hprod : 0 < ∏ p ∈ n.primeFactors, (p-1) := Finset.prod_pos fun p hp => by have := (Nat.prime_of_mem_primeFactors hp).two_le; omega
  apply (div_eq_iff (by exact_mod_cast hφ.ne')).mpr
  apply mul_right_cancel₀ (b := ((∏ p ∈ n.primeFactors, (p-1):ℕ):ℝ)) (by exact_mod_cast hprod.ne')
  rw [mul_right_comm _ (n.totient:ℝ),H,mul_comm _ (n.totient:ℝ)]
  exact_mod_cast he.symm

private theorem squarefree_phi_product {s : ℕ} (hs : Squarefree s) :
    (1:ℝ)/((s:ℝ)*s.totient) = ∏ p ∈ s.primeFactors, eulerTerm p := by
  have hphi : s.totient = ∏ p ∈ s.primeFactors, (p-1) := by
    rw [Nat.totient_eq_div_primeFactors_mul,Nat.prod_primeFactors_of_squarefree hs,Nat.div_self (Nat.pos_of_ne_zero hs.ne_zero),one_mul]
  have he (p : ℕ) (hp : p ∈ s.primeFactors) : eulerTerm p = (((p:ℝ)*((p-1:ℕ):ℝ)))⁻¹ := by
    simp only [eulerTerm,one_div,Nat.cast_sub (Nat.prime_of_mem_primeFactors hp).one_le,Nat.cast_one]
  rw [Finset.prod_congr rfl he, Finset.prod_inv_distrib,Finset.prod_mul_distrib,← Nat.cast_prod,← Nat.cast_prod,
    Nat.prod_primeFactors_of_squarefree hs,← hphi,one_div]

/-- The finite squarefree Euler sum controlling both factors of the sieve weight bound. -/
theorem squarefree_euler_sum_lt_two (S : Finset ℕ) (hs : ∀ s ∈ S, Squarefree s) :
    ∑ s ∈ S, (1:ℝ)/((s:ℝ)*s.totient) < 2 := by
  classical
  let P := S.biUnion Nat.primeFactors
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime := by
    obtain ⟨_,_,h⟩ := Finset.mem_biUnion.mp hp; exact Nat.prime_of_mem_primeFactors h
  have hsub : S.image Nat.primeFactors ⊆ P.powerset := by
    intro t ht; obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_powerset.mpr (fun p hp => Finset.mem_biUnion.mpr ⟨s,hs,hp⟩)
  have hinj : Set.InjOn Nat.primeFactors (S:Set ℕ) := by
    intro a ha b hb he
    rw [← Nat.prod_primeFactors_of_squarefree (hs a ha),← Nat.prod_primeFactors_of_squarefree (hs b hb),he]
  rw [Finset.sum_congr rfl (fun n hn => squarefree_phi_product (hs n hn))]
  calc
    _ = ∑ t ∈ S.image Nat.primeFactors, ∏ p ∈ t, eulerTerm p := (Finset.sum_image hinj).symm
    _ ≤ ∑ t ∈ P.powerset, ∏ p ∈ t, eulerTerm p := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro t ht _; apply Finset.prod_nonneg; intro p hp
      have H : (2:ℝ) ≤ p := by exact_mod_cast (hP p (Finset.mem_powerset.mp ht hp)).two_le
      exact div_nonneg zero_le_one (mul_nonneg (by positivity) (by linarith))
    _ = ∏ p ∈ P, sieveFactor p := (Finset.prod_one_add P).symm
    _ < _ := sieve_euler_product_lt_two P hP

/-- The average totient ratio over the first `Y` positive integers. -/
theorem sum_totient_ratio (Y : ℕ) : ∑ d ∈ Finset.Ioc 0 Y, (d:ℝ)/d.totient ≤ 2*Y := by
  classical
  let S := Finset.Ioc 0 Y
  let P := S.biUnion Nat.primeFactors
  let w (T : Finset ℕ) := ∏ p ∈ T, phiFactor p
  let m (T : Finset ℕ) := ∏ p ∈ T, p
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime := by
    obtain ⟨_,_,h⟩ := Finset.mem_biUnion.mp hp; exact Nat.prime_of_mem_primeFactors h
  have hrow (n : ℕ) (hn : n ∈ S) : (n:ℝ)/n.totient = ∑ T ∈ P.powerset, (if T ⊆ n.primeFactors then w T else 0) := by
    rw [phiFactor_product n (Finset.mem_Ioc.mp hn).1,Finset.prod_one_add,← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext T; simp only [Finset.mem_powerset, Finset.mem_filter]
    exact ⟨fun h => ⟨fun p hp => Finset.mem_biUnion.mpr ⟨n,hn,h hp⟩,h⟩,And.right⟩
  have heach (T : Finset ℕ) (hT : T ∈ P.powerset) :
      (∑ n ∈ S, if T ⊆ n.primeFactors then w T else 0) ≤ Y*(∏ p ∈ T, eulerTerm p) := by
    have hpr (p : ℕ) (hp : p ∈ T) := hP p (Finset.mem_powerset.mp hT hp)
    have hw : 0 ≤ w T := Finset.prod_nonneg (fun p hp => phiFactor_nonneg (hpr p hp))
    have hm : 0 < m T := Finset.prod_pos (fun p hp => (hpr p hp).pos)
    have hsub : S.filter (fun n => T ⊆ n.primeFactors) ⊆ S.filter (fun n => m T ∣ n) := by
      intro n hn; obtain ⟨hn,hsub⟩ := Finset.mem_filter.mp hn
      exact Finset.mem_filter.mpr ⟨hn,(Finset.prod_dvd_prod_of_subset T n.primeFactors id hsub).trans (Nat.prod_primeFactors_dvd n)⟩
    have hcnt := Finset.card_le_card hsub
    rw [Nat.Ioc_filter_dvd_card_eq_div] at hcnt
    have H : ((S.filter (fun n => T ⊆ n.primeFactors)).card:ℝ) ≤ (Y:ℝ)/m T := by
      apply (le_div_iff₀ (by exact_mod_cast hm)).mpr
      exact_mod_cast ((Nat.mul_le_mul_right _ hcnt).trans (Nat.div_mul_le_self Y (m T)))
    have hid : w T/(m T:ℝ) = ∏ p ∈ T, eulerTerm p := by
      simp only [w,m,Nat.cast_prod]; rw [← Finset.prod_div_distrib]; apply Finset.prod_congr rfl
      intro p _; simp only [phiFactor,eulerTerm,div_eq_mul_inv,mul_inv,one_mul]; exact mul_comm _ _
    rw [← Finset.sum_filter, Finset.sum_const,nsmul_eq_mul,← hid]
    exact (mul_le_mul_of_nonneg_right H hw).trans_eq (by ring)
  change (∑ n ∈ S, (n:ℝ)/n.totient) ≤ _
  rw [Finset.sum_congr rfl hrow,Finset.sum_comm]
  have H := Finset.sum_le_sum heach
  rw [← Finset.mul_sum,← Finset.prod_one_add] at H
  exact H.trans ((mul_le_mul_of_nonneg_left (sieve_euler_product_lt_two P hP).le (Nat.cast_nonneg Y)).trans_eq (mul_comm _ _))

end LonelyRunner
