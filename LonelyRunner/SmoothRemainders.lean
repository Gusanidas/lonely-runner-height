module

public import LonelyRunner.EulerStopping
public import LonelyRunner.RatioFactors

@[expose] public section

namespace LonelyRunner

open Finset

noncomputable def smoothWeight (p : ℕ) := (Real.sqrt (p:ℝ))⁻¹

private theorem pool_product (P : Finset ℕ) {n : ℕ} (hn : 0 < n) (hs : n.primeFactors ⊆ P) :
    n = ∏ p : P,(p:ℕ)^n.factorization p := by
  rw [Finset.prod_coe_sort (s := P) (f := fun p : ℕ => p^n.factorization p)]
  exact (Nat.prod_primeFactors_pow_factorization hn.ne').trans (Finset.prod_subset (f := fun p : ℕ => p^n.factorization p) hs fun p _ h =>
    by have H : n.factorization p=0 := Finsupp.notMem_support_iff.mp h; rw [H,pow_zero])

private theorem pool_weight (P : Finset ℕ) {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hA : a.primeFactors ⊆ P) (hB : b.primeFactors ⊆ P) :
    (∏ p : P,smoothWeight p^(a.factorization p+b.factorization p)) = (Real.sqrt ((a:ℝ)*b))⁻¹ := by
  have H := congrArg (fun n : ℕ => (n:ℝ)) (pool_product P ha hA)
  have J := congrArg (fun n : ℕ => (n:ℝ)) (pool_product P hb hB)
  simp only [Nat.cast_prod,Nat.cast_pow] at H J
  rw [H,J,← Finset.prod_mul_distrib,Real.sqrt_prod _ (fun i _ => mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (Nat.cast_nonneg _) _)),← Finset.prod_inv_distrib]
  apply Finset.prod_congr rfl; intro p _
  rw [← pow_add]; dsimp [smoothWeight]
  induction a.factorization p+b.factorization p with
  | zero => simp
  | succ n ih => rw [pow_succ,pow_succ,Real.sqrt_mul (pow_nonneg (Nat.cast_nonneg _) _),mul_inv,ih,mul_comm]

private theorem factor_of_positive {n p : ℕ} (h : 0 < n.factorization p) : p ∣ n := by
  by_contra hn; rw [Nat.factorization_eq_zero_of_not_dvd hn] at h; omega

private theorem exponent_axis {a b p : ℕ} (hp : p.Prime) (hc : a.Coprime b) :
    a.factorization p=0 ∨ b.factorization p=0 := by
  by_contra! h
  have hd := Nat.dvd_gcd (factor_of_positive (Nat.pos_of_ne_zero h.1)) (factor_of_positive (Nat.pos_of_ne_zero h.2))
  rw [hc.gcd_eq_one] at hd; exact hp.not_dvd_one hd

private theorem pivot_product {I : Type*} [Fintype I] [DecidableEq I] (w : I → ℝ) (n : I → ℕ) (p : I) (hn : 0 < n p) :
    (∏ i,w i^(n i-(if i=p then 1 else 0)))*w p = ∏ i,w i^(n i) := by
  calc
    _ = (∏ i,w i^(n i-(if i=p then 1 else 0)))*(∏ i,if i=p then w i else 1) := by simp
    _ = _ := by
      rw [← Finset.prod_mul_distrib]; apply Finset.prod_congr rfl; intro i _
      by_cases h : i=p
      · subst i; simp only [ite_true]; rw [← pow_succ,Nat.sub_add_cancel hn]
      · simp [h]

private theorem weight_good {p : ℕ} (hp : p.Prime) : 0 ≤ smoothWeight p ∧ smoothWeight p < 1 := by
  unfold smoothWeight
  have h : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have h' : (1:ℝ) < Real.sqrt (p:ℝ) := by nlinarith [Real.sq_sqrt (Nat.cast_nonneg p),Real.sqrt_nonneg (p:ℝ)]
  exact ⟨by positivity,(inv_lt_one₀ (by linarith)).mpr h'⟩

/-- The finite signed Euler sum for distinct reduced small-prime remainders. -/
theorem signed_smooth_overflow (P : Finset ℕ) (T : Finset (ℕ × ℕ)) (hP : ∀ p ∈ P,p.Prime)
    (hT : ∀ z ∈ T,1 < z.1 ∧ 0 < z.2 ∧ z.1.Coprime z.2 ∧ z.1.primeFactors ⊆ P ∧ z.2.primeFactors ⊆ P) :
    (∑ z ∈ T, Real.sqrt (z.1.minFac:ℝ)/Real.sqrt ((z.1:ℝ)*z.2)) ≤
      (∏ p : P,(1+smoothWeight p)/(1-smoothWeight p))*∑ p : P, ∏ i : P,if i ≤ p then (1+smoothWeight i)⁻¹ else 1 := by
  classical
  let key (z : T) (p : P) := (z.val.1.factorization p,z.val.2.factorization p)
  have he (z : T) := hT z z.property
  have hfac (z : T) : z.val.1.minFac ∈ z.val.1.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (he z).1.ne',Nat.minFac_dvd _,by have := (he z).1; omega⟩
  let pivot (z : T) : P := ⟨z.val.1.minFac,(he z).2.2.2.1 (hfac z)⟩
  have hpos (z : T) : 0 < (key z (pivot z)).1 :=
    (Nat.minFac_prime (he z).1.ne').factorization_pos_of_dvd (by have := (he z).1; omega) (Nat.minFac_dvd _)
  have hinj : Function.Injective key := by
    intro z t ht
    apply Subtype.ext; apply Prod.ext
    · rw [pool_product P (zero_lt_one.trans (he z).1) (he z).2.2.2.1,pool_product P (zero_lt_one.trans (he t).1) (he t).2.2.2.1]
      exact Finset.prod_congr rfl (fun p _ => congrArg ((p:ℕ)^·) (congrArg Prod.fst (congrFun ht p)))
    · rw [pool_product P (he z).2.1 (he z).2.2.2.2,pool_product P (he t).2.1 (he t).2.2.2.2]
      exact Finset.prod_congr rfl (fun p _ => congrArg ((p:ℕ)^·) (congrArg Prod.snd (congrFun ht p)))
  have H := numerator_euler_charge (Finset.univ:Finset T) key pivot (fun p : P => smoothWeight p)
    (fun p => weight_good (hP p p.property)) hinj.injOn (fun z _ p => exponent_axis (hP p p.property) (he z).2.2.1)
    (fun z _ => hpos z) (fun z _ i h => by
      by_contra! H; have hd := factor_of_positive (Nat.pos_of_ne_zero H)
      exact h.not_ge (Nat.minFac_le_of_dvd (hP i i.property).two_le hd))
  have W (z : T) : (∏ i : P,smoothWeight i^((key z i).1+(key z i).2-(if i=pivot z then 1 else 0))) =
      Real.sqrt (z.val.1.minFac:ℝ)/Real.sqrt ((z.val.1:ℝ)*z.val.2) := by
    have H := pivot_product (fun p : P => smoothWeight p) (fun p => (key z p).1+(key z p).2) (pivot z) (by have := hpos z; omega)
    rw [show (∏ p : P,smoothWeight p^((key z p).1+(key z p).2)) = _ from pool_weight P (zero_lt_one.trans (he z).1)
      (he z).2.1 (he z).2.2.2.1 (he z).2.2.2.2] at H
    change _*(Real.sqrt (z.val.1.minFac:ℝ))⁻¹=_ at H
    have hpos' : 0 < Real.sqrt (z.val.1.minFac:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast Nat.minFac_pos _)
    apply (mul_left_injective₀ (inv_ne_zero hpos'.ne')).eq_iff.mp
    rw [H]; field_simp [hpos'.ne']
  calc
    _ = ∑ z : T,Real.sqrt (z.val.1.minFac:ℝ)/Real.sqrt ((z.val.1:ℝ)*z.val.2) := (Finset.sum_attach T _).symm
    _ ≤ _ := by
      refine le_trans (Finset.sum_le_sum ?_) H
      intro z _
      rw [← W z]
      apply le_of_eq
      refine Finset.prod_congr rfl ?_
      intro i _
      by_cases hi : i = pivot z <;> simp [hi]

/-- The companion charge when only a denominator remainder survives. -/
theorem one_sided_smooth_overflow (P T : Finset ℕ) (hP : ∀ p ∈ P,p.Prime)
    (hT : ∀ n ∈ T,1 < n ∧ n.primeFactors ⊆ P) :
    (∑ n ∈ T,Real.sqrt (n.minFac:ℝ)/Real.sqrt (n:ℝ)) ≤
      (∏ p : P,1/(1-smoothWeight p))*∑ p : P,∏ i : P,if i < p then 1-smoothWeight i else 1 := by
  classical
  let key (n : T) (p : P) := n.val.factorization p
  have he (n : T) := hT n n.property
  have hf (n : T) : n.val.minFac ∈ P := (he n).2 (Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (he n).1.ne',
    Nat.minFac_dvd _,by have := (he n).1; omega⟩)
  let pivot (n : T) : P := ⟨n.val.minFac,hf n⟩
  have hpos (n : T) : 0 < key n (pivot n) := (Nat.minFac_prime (he n).1.ne').factorization_pos_of_dvd
    (by have := (he n).1; omega) (Nat.minFac_dvd _)
  have hinj : Function.Injective key := by
    intro n m h; apply Subtype.ext
    rw [pool_product P (zero_lt_one.trans (he n).1) (he n).2,pool_product P (zero_lt_one.trans (he m).1) (he m).2]
    exact Finset.prod_congr rfl (fun p _ => congrArg ((p:ℕ)^·) (congrFun h p))
  have H := denominator_euler_charge (Finset.univ:Finset T) key pivot (fun p : P => smoothWeight p)
    (fun p => weight_good (hP p p.property)) hinj.injOn (fun n _ => hpos n)
    (fun n _ p hp => by by_contra! h; exact hp.not_ge (Nat.minFac_le_of_dvd (hP p p.property).two_le (factor_of_positive (Nat.pos_of_ne_zero h))))
  have W (n : T) : (∏ i : P,smoothWeight i^(key n i-(if i=pivot n then 1 else 0))) =
      Real.sqrt (n.val.minFac:ℝ)/Real.sqrt (n.val:ℝ) := by
    have H := pivot_product (fun p : P => smoothWeight p) (key n) (pivot n) (hpos n)
    have hprod := pool_weight P (a := n.val) (b := 1) (zero_lt_one.trans (he n).1) (by decide)
      (he n).2 (by simp)
    simp only [Nat.factorization_one,Finsupp.zero_apply,Nat.add_zero,Nat.cast_one,mul_one] at hprod
    change (∏ p : P,smoothWeight p^(key n p))=_ at hprod
    rw [hprod] at H
    change _*(Real.sqrt (n.val.minFac:ℝ))⁻¹=_ at H
    have hpos' : 0 < Real.sqrt (n.val.minFac:ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast Nat.minFac_pos _)
    apply (mul_left_injective₀ (inv_ne_zero hpos'.ne')).eq_iff.mp
    rw [H]; field_simp [hpos'.ne']
  calc
    _ = ∑ n : T,Real.sqrt (n.val.minFac:ℝ)/Real.sqrt (n.val:ℝ) := (Finset.sum_attach T _).symm
    _ ≤ _ := by
      refine le_trans (Finset.sum_le_sum ?_) H
      intro n _
      rw [← W n]
      apply le_of_eq
      refine Finset.prod_congr rfl ?_
      intro i _
      by_cases hi : i = pivot n <;> simp [hi]

end LonelyRunner
