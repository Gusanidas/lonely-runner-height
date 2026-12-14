module

public import LonelyRunner.DenominatorOverflow
public import LonelyRunner.EnvelopeOperator
public import LonelyRunner.RemovedUnits

@[expose] public section

namespace LonelyRunner
open Finset

private def groupIndex (p : ℕ × ℕ) : Fin 6 :=
  let n := p.1*p.2
  if n ≤ 2^11 then 0 else if n ≤ 2^28 then 1 else if n ≤ 2^54 then 2 else if n ≤ 2^108 then 3
  else if 2^108 < p.1 then 4 else 5

private theorem group_limits (p : ℕ × ℕ) :
    (groupIndex p=0 → p.1*p.2 ≤ 2^11) ∧
    (groupIndex p=1 → 2^11 < p.1*p.2 ∧ p.1*p.2 ≤ 2^28) ∧
    (groupIndex p=2 → 2^28 < p.1*p.2 ∧ p.1*p.2 ≤ 2^54) ∧
    (groupIndex p=3 → 2^54 < p.1*p.2 ∧ p.1*p.2 ≤ 2^108) ∧
    (groupIndex p=4 → 2^108 < p.1) ∧
    (groupIndex p=5 → p.1 ≤ 2^108 ∧ 2^108 < p.1*p.2) := by
  unfold groupIndex; dsimp only
  split_ifs <;> simp_all

private theorem six_terms (g : Fin 6 → ℕ) :
    (∑ i,g i)=g 0+g 1+g 2+g 3+g 4+g 5 := by
  simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
  change g 0+(g 1+(g 2+(g 3+(g 4+g 5))))=_
  ring

/-- All six disjoint edge classes of the actual per-edge stopping decomposition.
The mode controls whether low-product edges incident to a rough unit are allowed. -/
theorem combined_graph_cost {G L R F N U V S} (H : RatioGeometry G L R F N U V S)
    {E : SpeedEdges} (hE : E ⊆ G) (hU : 0 < U) (hV : 0 < V) (hS : 0 < S)
    {s : ℝ} (hmode : s=31/1000 ∨ (s=1 ∧ ∀ z ∈ E,(N z).1*(N z).2 ≤ 2^54 → F z.1≠(1,1) ∧ F z.2≠(1,1))) :
    s*E.card ≤ denseCoefficient (U*V/S)*Real.sqrt S*Real.sqrt ((L.card:ℝ)*R.card) := by
  let T (i : Fin 6) := E.filter (fun z => groupIndex (N z)=i)
  have he (i : Fin 6) (z : ℕ × ℕ) (hz : z ∈ T i) := Finset.mem_filter.mp hz
  have ht (i : Fin 6) : T i ⊆ G := (Finset.filter_subset _ E).trans hE
  have h0 (z : ℕ × ℕ) (hz : z ∈ T 0) := (group_limits (N z)).1 (he 0 z hz).2
  have h1 (z : ℕ × ℕ) (hz : z ∈ T 1) := (group_limits (N z)).2.1 (he 1 z hz).2
  have h2 (z : ℕ × ℕ) (hz : z ∈ T 2) := (group_limits (N z)).2.2.1 (he 2 z hz).2
  have h3 (z : ℕ × ℕ) (hz : z ∈ T 3) := (group_limits (N z)).2.2.2.1 (he 3 z hz).2
  have h4 (z : ℕ × ℕ) (hz : z ∈ T 4) := (group_limits (N z)).2.2.2.2.1 (he 4 z hz).2
  have h5 (z : ℕ × ℕ) (hz : z ∈ T 5) := (group_limits (N z)).2.2.2.2.2 (he 5 z hz).2
  have hunit (i : Fin 6) (hcap : ∀ z ∈ T i,(N z).1*(N z).2 ≤ 2^54) :=
    hmode.imp_right (fun hs => And.intro hs.1 (fun z (hz : z ∈ T i) => hs.2 z (he i z hz).1 (hcap z hz)))
  have hs : s ≤ 1 := hmode.elim (fun h => h ▸ (by norm_num)) (fun h => h.1.le)
  let r := U*V/S
  let Z := Real.sqrt S*Real.sqrt ((L.card:ℝ)*R.card)
  let D₀ := separatedNorm r (171133064/10^10) (3204354/10^10)
  let D₁ := separatedNorm (2048*r) (286716773/10^10) (8678663/10^10)
  let D₂ := separatedNorm r (286716773/10^10) (8678663/10^10)
  let K := boxKernel r
  let mid := 1/Real.sqrt ((2:ℝ)^11)
  let full := 1/Real.sqrt ((2:ℝ)^108)*4285100000000
  let one := 109*(1/Real.sqrt ((2:ℝ)^107))*8129930
  have hc0 : s*(T 0).card ≤ D₀*Z := by
    have H' := early_class_cost H (ht 0) hU hV hS (Or.inl rfl : 11=11 ∨ 11=28) (by norm_num : (0:ℝ)<1)
      (fun z hz => ⟨by have hh := H.small z (ht 0 hz); exact_mod_cast Nat.mul_pos hh.1 hh.2.1,h0 z hz⟩)
      axis_interior_87.1 axis_interior_87.2 (le_refl _) (hunit 0 (fun z hz => (h0 z hz).trans (by decide)))
    simpa only [Real.sqrt_one,div_one,mul_one,one_mul,Z,D₀,r,mul_assoc] using H'
  have hc1 : s*(T 1).card ≤ mid*D₁*Z := by
    have H' := early_class_cost H (ht 1) hU hV hS (Or.inr rfl : 28=11 ∨ 28=28) (by norm_num : (0:ℝ)<2^11)
      (fun z hz => ⟨by exact_mod_cast (h1 z hz).1.le,(h1 z hz).2⟩)
      axis_interior_53.1 axis_interior_53.2 (by norm_num) (hunit 1 (fun z hz => (h1 z hz).2.trans (by decide)))
    norm_num only [show (2:ℝ)^11=2048 by norm_num] at H'
    apply H'.trans_eq; dsimp only [mid,D₁,r,Z]; norm_num only [show (2:ℝ)^11=2048 by norm_num]; ring
  have hc2 : s*(T 2).card ≤ (tailQ 27:ℝ)*D₂*Z := by
    have H' := dyadic_groups_cost H (ht 2) hU hV hS true hs h2 (fun _ => hunit 2 (fun z hz => (h2 z hz).2))
    change s*(T 2).card ≤ (tailQ 27:ℝ)*D₂*Real.sqrt S*Real.sqrt ((L.card:ℝ)*R.card) at H'
    exact H'.trans_eq (mul_assoc _ _ _)
  have hc3 : s*(T 3).card ≤ (tailQ 53:ℝ)*K*Z := by
    have H' := dyadic_groups_cost H (ht 3) hU hV hS false hs h3 (fun h => nomatch h)
    change s*(T 3).card ≤ (tailQ 53:ℝ)*K*Real.sqrt S*Real.sqrt ((L.card:ℝ)*R.card) at H'
    exact H'.trans_eq (mul_assoc _ _ _)
  have hc4 : s*(T 4).card ≤ full*K*Z := by
    have H' := numerator_overflow_cost H (ht 4) hU hV hS h4
    exact (mul_le_of_le_one_left (Nat.cast_nonneg _) hs).trans (H'.trans_eq (by change _*_*_*_=_*_*(_*_); ring))
  have hc5 : s*(T 5).card ≤ one*K*Z := by
    have H' := denominator_overflow_cost H (ht 5) hU hV hS h5
    exact (mul_le_of_le_one_left (Nat.cast_nonneg _) hs).trans (H'.trans_eq (by change _*_*_*_=_*_*(_*_); ring))
  have htSum : (E.card:ℝ) = (T 0).card+(T 1).card+(T 2).card+(T 3).card+(T 4).card+(T 5).card := by
    have h := Finset.card_eq_sum_card_fiberwise (s := E) (t := (Finset.univ:Finset (Fin 6)))
      (f := fun z => groupIndex (N z)) (fun _ _ => Finset.mem_univ _)
    change E.card=∑ i : Fin 6,(T i).card at h
    rw [six_terms] at h; exact_mod_cast h
  have hcombined : s*E.card ≤ (D₀+mid*D₁+(tailQ 27:ℝ)*D₂+((tailQ 53:ℝ)+full+one)*K)*Z := by
    rw [htSum]; linarith only [hc0,hc1,hc2,hc3,hc4,hc5]
  have hD₁ : 0 ≤ D₁ := separatedNorm_nonneg (by norm_num) (by norm_num)
  have hD₂ : 0 ≤ D₂ := separatedNorm_nonneg (by norm_num) (by norm_num)
  have hK : 0 ≤ K := boxKernel_nonneg r
  have hZ : 0 ≤ Z := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  obtain ⟨b₁,b₂,b₃⟩ := dyadic_costs
  have hC : D₀+mid*D₁+(tailQ 27:ℝ)*D₂+((tailQ 53:ℝ)+full+one)*K ≤ denseCoefficient r := by
    change _ ≤ D₀+(22097087/10^9)*D₁+(8963185/10^9)*D₂+(239971/10^9)*K
    change mid ≤ _ at b₁; change (tailQ 53:ℝ)+full+one ≤ _ at b₃
    linarith only [mul_le_mul_of_nonneg_right b₁ hD₁,mul_le_mul_of_nonneg_right b₂ hD₂,mul_le_mul_of_nonneg_right b₃ hK]
  exact hcombined.trans ((mul_le_mul_of_nonneg_right hC hZ).trans_eq (mul_assoc _ _ _).symm)

end LonelyRunner
