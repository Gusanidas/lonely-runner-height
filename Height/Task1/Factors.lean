module

public import Height.Task1.Period
public import Mathlib.Algebra.BigOperators.Associated

@[expose] public section

/-! Expose whole prime powers, even if the denominator contains more
powers of a given prime than the period does. -/
namespace Height.Work1
open Finset
noncomputable section

def part (n : ℕ) (P : Finset ℕ) : ℕ := ∏ p ∈ P, p ^ n.factorization p

lemma part_dvd {n : ℕ} (hn : 0 < n) {P : Finset ℕ} (hs : P ⊆ n.primeFactors) :
    part n P ∣ n := by
  have h := prod_dvd_prod_of_subset _ _ (fun p => p ^ n.factorization p) hs
  rwa [← Nat.prod_primeFactors_pow_factorization hn.ne'] at h

lemma part_primes {n : ℕ} (hn : 0 < n) {P : Finset ℕ} (hs : P ⊆ n.primeFactors) :
    (part n P).primeFactors = P := by
  ext p
  constructor
  · intro hp
    obtain ⟨pp,dv,_⟩ := Nat.mem_primeFactors.mp hp
    obtain ⟨q,hq,h⟩ := (pp.prime.dvd_finsetProd_iff _).mp dv
    have e := (Nat.dvd_prime (Nat.prime_of_mem_primeFactors (hs hq))).mp
      (pp.dvd_of_dvd_pow h)
    rwa [e.resolve_left pp.ne_one]
  · intro hp
    obtain ⟨pp,dv,_⟩ := Nat.mem_primeFactors.mp (hs hp)
    exact pp.mem_primeFactors ((dvd_pow_self _ (pp.factorization_pos_of_dvd hn.ne' dv).ne').trans
      (dvd_prod_of_mem (fun q => q ^ n.factorization q) hp))
      (Nat.pos_of_dvd_of_pos (part_dvd hn hs) hn).ne'

lemma seven_factors {n : ℕ} (hn : 0 < n) {Y : ℝ} (hy : 0 ≤ Y)
    (large : ∀ p ∈ n.primeFactors, Y ≤ p) (many : 7 ≤ n.primeFactors.card) :
    ∃ P ⊆ n.primeFactors, P.card = 7 ∧ Y^7 ≤ (part n P : ℝ) := by
  obtain ⟨P,hs,hc⟩ := exists_subset_card_eq many
  refine ⟨P,hs,hc,?_⟩
  rw [← hc, ← prod_const]
  unfold part
  rw [Nat.cast_prod]
  apply prod_le_prod₀ (fun _ _ => hy)
  intro p hp
  obtain ⟨pp,dv,_⟩ := Nat.mem_primeFactors.mp (hs hp)
  exact (large p (hs hp)).trans (Nat.cast_le.mpr
    (Nat.le_of_dvd (pow_pos pp.pos _) (dvd_pow_self _ (pp.factorization_pos_of_dvd hn.ne' dv).ne')))

lemma six_or_long {n : ℕ} (hn : 0 < n) {Y X : ℝ} (hy : 0 ≤ Y) (hx : X < Y^7)
    (large : ∀ p ∈ n.primeFactors, Y ≤ p) (short : (n:ℝ) ≤ X) :
    n.primeFactors.card ≤ 6 := by
  by_contra! h
  obtain ⟨P,hs,_,big⟩ := seven_factors hn hy large h
  exact hx.not_ge (big.trans ((Nat.cast_le.mpr (Nat.le_of_dvd hn (part_dvd hn hs))).trans short))

theorem expose_long {n : ℕ} (hn : 0 < n) {Y X : ℝ} (hy : 0 ≤ Y) (hx : X < Y^7)
    (large : ∀ p ∈ n.primeFactors, Y ≤ p) (long : X < (n:ℝ)) :
    ∃ P ⊆ n.primeFactors, P.card ≤ 7 ∧ X < (part n P : ℝ) := by
  by_cases h : 7 ≤ n.primeFactors.card
  · obtain ⟨P,hs,hc,big⟩ := seven_factors hn hy large h
    exact ⟨P,hs,hc.le,hx.trans_le big⟩
  · exact ⟨_,Subset.refl _,by omega,by
      simpa only [part, ← Nat.prod_primeFactors_pow_factorization hn.ne'] using long⟩

lemma composite_large {n : ℕ} (hn : 1 < n) (nc : ¬n.Prime) {Y : ℝ} (hy : 0 ≤ Y)
    (large : ∀ p ∈ n.primeFactors, Y ≤ p) : Y^2 ≤ (n:ℝ) := by
  obtain ⟨p,pp,q,hq⟩ := Nat.exists_prime_and_dvd hn.ne'
  have np : 0 < n := by omega
  have nq : q ≠ 1 := by
    intro e
    rw [e, mul_one] at hq
    exact nc (hq.symm ▸ pp)
  obtain ⟨r,pr,dr⟩ := Nat.exists_prime_and_dvd nq
  have qn : q ∣ n := hq.symm ▸ dvd_mul_left q p
  have yp := large p (pp.mem_primeFactors ⟨q,hq⟩ np.ne')
  have yr := large r (pr.mem_primeFactors (dr.trans qn) np.ne')
  have yq := yr.trans (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos qn np) dr))
  rw [sq,hq,Nat.cast_mul]
  exact mul_le_mul yp yq hy (by positivity)

end
end Height.Work1
