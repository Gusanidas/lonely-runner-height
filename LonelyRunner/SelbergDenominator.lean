module

public import LonelyRunner.SelbergNorm
public import Mathlib.NumberTheory.EulerProduct.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.RingTheory.Radical.NatInt

@[expose] public section

namespace LonelyRunner

open Finset UniqueFactorizationMonoid

private theorem inverse_sum_factored (r : ℕ) (hr : 0 < r) :
    HasSum (fun m : Nat.factoredNumbers r.primeFactors => ((m.val:ℕ):ℝ)⁻¹) ((r:ℝ)/r.totient) := by
  let f (n : ℕ) : ℝ := (n:ℝ)⁻¹
  have hsum (p : ℕ) (hp : p.Prime) : HasSum (fun k : ℕ => f (p^k)) (1-(p:ℝ)⁻¹)⁻¹ := by
    have H : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    simpa [f,inv_pow] using hasSum_geometric_of_lt_one (inv_nonneg.mpr (by positivity : 0 ≤ (p:ℝ))) ((inv_lt_one₀ (by positivity : 0 < (p:ℝ))).mpr H)
  have H := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum (f := f)
    (by simp [f]) (fun _ => by simp [f,mul_comm]) (fun {p} hp => by
      simpa [Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ ((p:ℝ)^_)⁻¹),f] using (hsum p hp).summable) r.primeFactors).2
  have hfilter : r.primeFactors.filter Nat.Prime = r.primeFactors := Finset.filter_eq_self.mpr fun _ h => Nat.prime_of_mem_primeFactors h
  rw [hfilter,Finset.prod_congr rfl (fun p hp => (hsum p (Nat.prime_of_mem_primeFactors hp)).tsum_eq),
    Finset.prod_inv_distrib] at H
  have hφ : (r.totient:ℝ) = r*(∏ p ∈ r.primeFactors, (1-(p:ℝ)⁻¹)) := by
    simpa only [Rat.cast_natCast,Rat.cast_mul,Rat.cast_prod,Rat.cast_sub,Rat.cast_one,Rat.cast_inv] using congrArg (fun q : ℚ => (q:ℝ)) (Nat.totient_eq_mul_prod_factors r)
  have hr' : (r:ℝ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [hφ,div_mul_eq_div_div,div_self hr',one_div]
  exact H

private theorem radical_fiber_bound (S : Finset ℕ) (hS : ∀ n ∈ S, 0 < n) (r : ℕ) (hr : 0 < r)
    (hf : ∀ n ∈ S, radical n = r) : (∑ n ∈ S, (n:ℝ)⁻¹) ≤ 1/(r.totient:ℝ) := by
  classical
  have hdvd (n : S) : r ∣ n.val := hf n n.property ▸ radical_dvd_self
  have hmul (n : S) := Nat.div_mul_cancel (hdvd n)
  let g (n : S) : Nat.factoredNumbers r.primeFactors := ⟨n.val/r,
    Nat.mem_factoredNumbers_iff_primeFactors_subset.mpr ⟨by
      intro h; have H := hmul n; rw [h,zero_mul] at H; exact (hS n n.property).ne' H.symm,
      by nth_rw 2 [← hf n n.property]; rw [Nat.primeFactors_radical]; exact Nat.primeFactors_mono (Nat.div_dvd_of_dvd (hdvd n)) (hS n n.property).ne'⟩⟩
  have hi : Function.Injective g := by
    intro n m h; apply Subtype.ext; have H : n.val/r = m.val/r := congrArg Subtype.val h
    rw [← hmul n,← hmul m,H]
  have H := sum_le_hasSum (Finset.univ.image g) (fun _ _ => by positivity) (inverse_sum_factored r hr)
  rw [Finset.sum_image (Set.injOn_of_injective hi)] at H
  have hrel (n : S) : (n.val:ℝ)⁻¹ = (r:ℝ)⁻¹ * (((g n).val:ℝ)⁻¹) := by
    change _ = (r:ℝ)⁻¹ * (((n.val/r:ℕ):ℝ)⁻¹)
    have h : ((n.val/r:ℕ):ℝ)*(r:ℝ) = n.val := by exact_mod_cast hmul n
    rw [← h,mul_inv,mul_comm]
  calc
    _ = ∑ n : S, (n.val:ℝ)⁻¹ := (Finset.sum_attach S _).symm
    _ = (r:ℝ)⁻¹ * ∑ n : S, ((g n).val:ℝ)⁻¹ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun n _ => hrel n
    _ ≤ (r:ℝ)⁻¹*((r:ℝ)/r.totient) := mul_le_mul_of_nonneg_left H (by positivity)
    _ = _ := by field_simp [show (r:ℝ) ≠ 0 by exact_mod_cast hr.ne']

/-- Grouping the harmonic sum by its prime support gives the Selberg denominator. -/
theorem harmonic_le_sieveDenom (z : ℕ) : (harmonic z : ℝ) ≤ sieveDenom z := by
  classical
  let S := Finset.Ioc 0 z
  have hmap (n : ℕ) (hn : n ∈ S) : radical n ∈ sieveSupport z := by
    have H := Finset.mem_Ioc.mp hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨Nat.radical_pos _,(Nat.radical_le_self_iff.mpr H.1.ne').trans H.2⟩,squarefree_radical⟩
  have hH : (harmonic z : ℝ) = ∑ n ∈ S, (n:ℝ)⁻¹ := by
    dsimp [S]; clear hmap S; induction z with
    | zero => simp
    | succ k ih => rw [harmonic_succ,Rat.cast_add,ih,Finset.sum_Ioc_succ_top (by omega : 0 ≤ k)]; simp only [Rat.cast_inv,Rat.cast_natCast]
  rw [hH,← Finset.sum_fiberwise_of_maps_to hmap]
  exact Finset.sum_le_sum (fun r hr => radical_fiber_bound _ (fun n hn => (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1) r
    (Finset.mem_Ioc.mp (Finset.mem_filter.mp hr).1).1 (fun _ h => (Finset.mem_filter.mp h).2))

/-- The lower bound needed at the exponentially large sieve levels. -/
theorem sieveDenom_log_lower {z : ℕ} (hz : 0 < z) : Real.log z + 1/2 < sieveDenom z := by
  have H := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' z
  simp only [Real.eulerMascheroniSeq',hz.ne',ite_false] at H
  linarith only [H,Real.one_half_lt_eulerMascheroniConstant,harmonic_le_sieveDenom z]

end LonelyRunner
