module

public import LonelyRunner.StarSeparation
public import LonelyRunner.ValuationGraph

@[expose] public section

namespace LonelyRunner

open Finset
open scoped Classical

/-- Prime factors present in at least one of the speeds. -/
def speedPrimes (V : Finset ℕ) := V.biUnion Nat.primeFactors
def smallSpeedPrimes (V : Finset ℕ) := (speedPrimes V).filter (· ≤ 1270)
def largeSpeedPrimes (V : Finset ℕ) := (speedPrimes V).filter (1270 < ·)
noncomputable def fixedSpeedPrimes (V L R : Finset ℕ) :=
  (largeSpeedPrimes V).filter (fun p => constantValuation L p ∧ constantValuation R p)
noncomputable def activeSpeedPrimes (V L R : Finset ℕ) := largeSpeedPrimes V \ fixedSpeedPrimes V L R

theorem largeSpeedPrimes_mem {V : Finset ℕ} {p : ℕ} (h : p ∈ largeSpeedPrimes V) :
    p.Prime ∧ 1270 < p := by
  obtain ⟨hp,hr⟩ := mem_filter.mp h
  obtain ⟨v,_,hv⟩ := mem_biUnion.mp hp
  exact ⟨(Nat.mem_primeFactors.mp hv).1,hr⟩

theorem activeSpeedPrimes_mem {V L R : Finset ℕ} {p : ℕ} (h : p ∈ activeSpeedPrimes V L R) :
    p.Prime ∧ 1270 < p ∧ ¬(constantValuation L p ∧ constantValuation R p) := by
  obtain ⟨hp,hf⟩ := mem_sdiff.mp h
  obtain ⟨h₁,h₂⟩ := largeSpeedPrimes_mem hp
  exact ⟨h₁,h₂,fun h => hf (mem_filter.mpr ⟨hp,h⟩)⟩

theorem speed_partition (V L R : Finset ℕ) :
    (∀ v ∈ V,v.primeFactors ⊆ smallSpeedPrimes V ∪ fixedSpeedPrimes V L R ∪ activeSpeedPrimes V L R) ∧
    Disjoint (smallSpeedPrimes V) (fixedSpeedPrimes V L R) ∧
    Disjoint (smallSpeedPrimes V ∪ fixedSpeedPrimes V L R) (activeSpeedPrimes V L R) := by
  have H {p : ℕ} (hs : p ∈ smallSpeedPrimes V) (hl : p ∈ largeSpeedPrimes V) : False :=
    (mem_filter.mp hs).2.not_gt (mem_filter.mp hl).2
  refine ⟨?_,Finset.disjoint_left.mpr (fun p hs hf => H hs (mem_filter.mp hf).1),?_⟩
  · intro v hv p hp
    have hm : p ∈ speedPrimes V := mem_biUnion.mpr ⟨v,hv,hp⟩
    by_cases h : p ≤ 1270
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hm,h⟩))
    · have hL : p ∈ largeSpeedPrimes V := mem_filter.mpr ⟨hm,lt_of_not_ge h⟩
      by_cases hf : p ∈ fixedSpeedPrimes V L R
      · exact mem_union_left _ (mem_union_right _ hf)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨hL,hf⟩)
  · apply Finset.disjoint_left.mpr; intro p h ha
    obtain ⟨hl,hf⟩ := mem_sdiff.mp ha
    exact (mem_union.mp h).elim (fun hs => H hs hl) hf

theorem fixed_factors_common {V L R : Finset ℕ} {u u' v v' : ℕ}
    (hu : u ∈ L) (hu' : u' ∈ L) (hv : v ∈ R) (hv' : v' ∈ R) :
    let F := fixedSpeedPrimes V L R
    ratioPart F u.factorization v.factorization = ratioPart F u'.factorization v'.factorization ∧
    primePart F u=primePart F u' ∧ primePart F v=primePart F v' := by
  have H (p : ℕ) (hp : p ∈ fixedSpeedPrimes V L R) :
      u.factorization p=u'.factorization p ∧ v.factorization p=v'.factorization p :=
    ⟨(mem_filter.mp hp).2.1 u hu u' hu',(mem_filter.mp hp).2.2 v hv v' hv'⟩
  exact ⟨prod_congr rfl (fun p hp => by rw [(H p hp).1,(H p hp).2]),
    prod_congr rfl (fun p hp => by rw [(H p hp).1]),prod_congr rfl (fun p hp => by rw [(H p hp).2])⟩

/-- All three oriented budgets for actual speed ratios on a reference-hitting edge. -/
theorem oriented_edge_budgets {V L R : Finset ℕ} (k : ℕ → ℕ) {u v : ℕ}
    (hu : 0 < u) (hv : 0 < v) (huV : u ∈ V) (hvV : v ∈ V) (huL : u ∈ L) (hvR : v ∈ R)
    (hit : ∀ p ∈ activeSpeedPrimes V L R,u.factorization p=k p ∨ v.factorization p=k p)
    {B D : ℝ} (hb₁ : ((u/u.gcd v:ℕ):ℝ) ≤ B) (hb₂ : ((v/v.gcd u:ℕ):ℝ) ≤ B)
    (hd : ((u/u.gcd v:ℕ):ℝ)*((v/v.gcd u:ℕ):ℝ) ≤ D) :
    let F := fixedSpeedPrimes V L R
    let A := activeSpeedPrimes V L R
    let M := smallSpeedPrimes V
    let c := ratioPart A u.factorization k
    let d := ratioPart A k u.factorization
    let f := ratioPart A v.factorization k
    let g := ratioPart A k v.factorization
    let N := ratioPart M u.factorization v.factorization
    let Q := ratioPart M v.factorization u.factorization
    let J := ratioPart F u.factorization v.factorization
    let K := ratioPart F v.factorization u.factorization
    valuationGain (largeSpeedPrimes V) L R=J*K ∧
      (N:ℝ)*(c*g) ≤ B/J ∧ (Q:ℝ)*(d*f) ≤ B/K ∧
      (N:ℝ)*Q*(c*d*(f*g)) ≤ D/(J*K) := by
  dsimp only
  let F := fixedSpeedPrimes V L R
  let A := activeSpeedPrimes V L R
  let M := smallSpeedPrimes V
  have hp (p : ℕ) (hm : p ∈ F) : 0 < p := (largeSpeedPrimes_mem (mem_filter.mp hm).1).1.pos
  have hJ : (0:ℝ) < ratioPart F u.factorization v.factorization := by exact_mod_cast ratioPart_pos F _ _ hp
  have hK : (0:ℝ) < ratioPart F v.factorization u.factorization := by exact_mod_cast ratioPart_pos F _ _ hp
  obtain ⟨cover,hs,ha⟩ := speed_partition V L R
  have h₁ := good_edge_numerator hu hv M F A (cover u huV) hs ha k hit
  have h₂ := good_edge_numerator hv hu M F A (cover v hvV) hs ha k (fun p h => (hit p h).symm)
  rw [h₁] at hb₁ hd
  rw [h₂] at hb₂ hd
  simp only [Nat.cast_mul] at hb₁ hb₂ hd
  refine ⟨valuationGain_fixed_parts (largeSpeedPrimes V) L R huL hvR,(le_div_iff₀ hJ).mpr ?_,(le_div_iff₀ hK).mpr ?_,
    (le_div_iff₀ (mul_pos hJ hK)).mpr ?_⟩
  · convert hb₁ using 1; ring
  · convert hb₂ using 1; ring
  · convert hd using 1; ring

end LonelyRunner
