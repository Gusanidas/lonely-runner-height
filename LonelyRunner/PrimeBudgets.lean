module

public import LonelyRunner.PrimeData1
public import LonelyRunner.PrimeData2
public import LonelyRunner.PrimeData3
public import LonelyRunner.PrimeData4
public import LonelyRunner.PrimeData5
public import LonelyRunner.PrimeTailCosts
public import LonelyRunner.DensitySwitch

@[expose] public section

namespace LonelyRunner

open Finset

def primeBandId (p : ℕ) : Fin 5 :=
  if p < 5081 then 0 else if p < 20321 then 1 else if p < 81281 then 2 else if p < 325121 then 3 else 4

def bandCost (i : Fin 5) := primeCostBands[i.val]'(by change i.val<5; exact i.isLt)

private theorem bounded_prime_cost {bs : List PrimeBlock} {lo hi scale r a : ℕ}
    (chain : primeChain hi lo bs=true) (hv : ∀ b ∈ bs,b.Numeric ∧ b.Counted)
    (hnum : scale*relNumerator bs ≤ r*2^64 ∧ scale*absNumerator bs ≤ a*2^64) (hscale : 0 < scale)
    (P : Finset ℕ) (t : ℕ → ℝ) (hp : ∀ p ∈ P,p.Prime ∧ lo ≤ p ∧ p < hi) (ht : ∀ p ∈ P, FeasibleMissing p (t p)) :
    (∑ p ∈ P,(t p)^(14/10:ℝ)) ≤ r/(scale:ℝ) ∧ (∑ p ∈ P,(t p)^2) ≤ a/(scale:ℝ) := by
  have H := prime_band_cost bs lo hi P t chain hv hp ht
  have hdiv {m k : ℕ} (hm : scale*m ≤ k*2^64) : (m:ℝ)/2^64 ≤ k/(scale:ℝ) := by
    apply (div_le_div_iff₀ (by norm_num) (by exact_mod_cast hscale)).mpr
    rw [mul_comm (m:ℝ)]; exact_mod_cast hm
  exact ⟨H.1.trans (hdiv hnum.1),H.2.trans (hdiv hnum.2)⟩

private theorem fifth_finite_exact : 10^9*relNumerator primeBand5 ≤ 30693262*2^64 ∧
    10^9*absNumerator primeBand5 ≤ 68549*2^64 := by constructor <;> decide +kernel

/-- All five prime bands, with the entire infinite remainder included in the fifth band. -/
theorem prime_band_totals (P : Finset ℕ) (t : ℕ → ℝ) (hP : ∀ p ∈ P, p.Prime ∧ 1270 < p)
    (ht : ∀ p ∈ P, FeasibleMissing p (t p)) (i : Fin 5) :
    let A := P.filter (fun p => primeBandId p=i)
    (∑ p ∈ A,(t p)^(14/10:ℝ)) ≤ ((bandCost i).1:ℝ) ∧ (∑ p ∈ A,(t p)^2) ≤ ((bandCost i).2:ℝ) := by
  let A := P.filter (fun p => primeBandId p=i)
  have hp (p : ℕ) (hm : p ∈ A) := hP p (Finset.mem_filter.mp hm).1
  have ha (p : ℕ) (hm : p ∈ A) := ht p (Finset.mem_filter.mp hm).1
  have hi (p : ℕ) (hm : p ∈ A) := (Finset.mem_filter.mp hm).2
  change (∑ p ∈ A,(t p)^(14/10:ℝ)) ≤ _ ∧ (∑ p ∈ A,(t p)^2) ≤ _
  fin_cases i
  · have H := bounded_prime_cost primeBand1_chain primeBand1_verified primeBand1_numerators (by decide)
      A t (fun p hm => by
        have h := hi p hm; have hl := (hp p hm).2
        refine ⟨(hp p hm).1,?_⟩; have hh := congrArg Fin.val h; unfold primeBandId at hh; split_ifs at hh
        all_goals norm_num at hh
        all_goals omega) ha
    norm_num [bandCost,primeCostBands] at H ⊢
    exact H
  · have H := bounded_prime_cost primeBand2_chain primeBand2_verified primeBand2_numerators (by decide)
      A t (fun p hm => by
        have h := hi p hm; have hl := (hp p hm).2
        refine ⟨(hp p hm).1,?_⟩; have hh := congrArg Fin.val h; unfold primeBandId at hh; split_ifs at hh
        all_goals norm_num at hh
        all_goals omega) ha
    norm_num [bandCost,primeCostBands] at H ⊢
    exact H
  · have H := bounded_prime_cost primeBand3_chain primeBand3_verified primeBand3_numerators (by decide)
      A t (fun p hm => by
        have h := hi p hm; have hl := (hp p hm).2
        refine ⟨(hp p hm).1,?_⟩; have hh := congrArg Fin.val h; unfold primeBandId at hh; split_ifs at hh
        all_goals norm_num at hh
        all_goals omega) ha
    norm_num [bandCost,primeCostBands] at H ⊢
    exact H
  · have H := bounded_prime_cost primeBand4_chain primeBand4_verified primeBand4_numerators (by decide)
      A t (fun p hm => by
        have h := hi p hm; have hl := (hp p hm).2
        refine ⟨(hp p hm).1,?_⟩; have hh := congrArg Fin.val h; unfold primeBandId at hh; split_ifs at hh
        all_goals norm_num at hh
        all_goals omega) ha
    norm_num [bandCost,primeCostBands] at H ⊢
    exact H
  · let U := A.filter (· < 1048577)
    let V := A.filter (fun p => ¬ p < 1048577)
    have HU := bounded_prime_cost primeBand5_chain primeBand5_verified fifth_finite_exact (by decide) U t
      (fun p hm => by
        obtain ⟨hm,hk⟩ := Finset.mem_filter.mp hm
        have h := hi p hm; have hl := (hp p hm).2
        refine ⟨(hp p hm).1,?_,hk⟩; have hh := congrArg Fin.val h; unfold primeBandId at hh; split_ifs at hh
        all_goals norm_num at hh
        all_goals omega) (fun p hm => ha p (Finset.mem_filter.mp hm).1)
    have HV := prime_tail_costs V t (fun p hm => by
      obtain ⟨hm,h⟩ := Finset.mem_filter.mp hm; exact ⟨(hp p hm).1,by omega⟩) (fun p hm => ha p (Finset.mem_filter.mp hm).1)
    have hsplit (f : ℕ → ℝ) : ∑ p ∈ A,f p = (∑ p ∈ U,f p)+(∑ p ∈ V,f p) :=
      (Finset.sum_filter_add_sum_filter_not A (· < 1048577) f).symm
    rw [hsplit,hsplit (fun p => (t p)^2)]
    constructor
    · exact (add_le_add HU.1 HV.1).trans (by norm_num [bandCost,primeCostBands])
    · exact (add_le_add HU.2 HV.2).trans (by norm_num [bandCost,primeCostBands])

end LonelyRunner
