module

public import LonelyRunner.CombinedGraph
public import LonelyRunner.GoodGeometry
public import LonelyRunner.OperatorContradiction

@[expose] public section

namespace LonelyRunner
open Finset
open scoped Classical

/-- The selected rectangle cannot meet the strict quality and the powered cell bound at once. -/
theorem exclude_selected_rectangle {V L R : Finset ℕ} (hn : 2^116 ≤ V.card) (hp : ∀ u ∈ V,0 < u)
    (hL : L ⊆ V \ hasClosePredecessor V (2^109)) (hR : R ⊆ V \ hasClosePredecessor V (2^109))
    (E : SpeedEdges) (k : ℕ → ℕ) {B d t f : ℝ} (hB : 0 < B) (hd : 0 < d) (ht : 0 < t)
    (he : (rectangleEdges E L R).Nonempty)
    (hgeo : ∀ z ∈ E, ((z.1/z.1.gcd z.2:ℕ):ℝ) ≤ B*V.card/t ∧ ((z.2/z.2.gcd z.1:ℕ):ℝ) ≤ B*V.card/t ∧
        ((z.1/z.1.gcd z.2:ℕ):ℝ)*((z.2/z.2.gcd z.1:ℕ):ℝ) ≤ d*(V.card:ℝ)^2/t)
    (hbudget : let size := (L.card:ℝ)*R.card
      (((rectangleEdges E L R) \ goodEdges (activeSpeedPrimes V L R) k (rectangleEdges E L R)).card:ℝ)/size ≤
        discardedEnvelope ((rectangleEdges E L R).card/size))
    (hquality : let size := (L.card:ℝ)*R.card
      f^40*(V.card:ℝ)^24 < ((rectangleEdges E L R).card/size)^40*size^12*(valuationGain (largeSpeedPrimes V) L R:ℝ)^11)
    (hcert : d^11*(denseCoefficient (B^2/(d*t)))^22 ≤ f^40*t^11*(951664/10^6)^22) : False := by
  let G := rectangleEdges E L R
  let A := activeSpeedPrimes V L R
  let Good := goodEdges A k G
  let F := roughFraction V L R k
  let N (z : ℕ × ℕ) := smallRatio V z.1 z.2
  let Clean := trimmedEdges Good F N
  obtain ⟨z,hz⟩ := he
  obtain ⟨hl,hr⟩ := Finset.mem_product.mp (Finset.mem_inter.mp hz).2
  let fixed := fixedSpeedPrimes V L R
  let J : ℝ := ratioPart fixed z.1.factorization z.2.factorization
  let K : ℝ := ratioPart fixed z.2.factorization z.1.factorization
  have hpF (p : ℕ) (hm : p ∈ fixed) := (largeSpeedPrimes_mem (Finset.mem_filter.mp hm).1).1.pos
  have hJ : 0 < J := by dsimp [J]; exact_mod_cast ratioPart_pos fixed _ _ hpF
  have hK : 0 < K := by dsimp [K]; exact_mod_cast ratioPart_pos fixed _ _ hpF
  let gain : ℝ := valuationGain (largeSpeedPrimes V) L R
  have hgain : gain=J*K := by
    dsimp only [gain,J,K]
    exact_mod_cast valuationGain_fixed_parts (largeSpeedPrimes V) L R hl hr
  have hn' : 0 < (V.card:ℝ) := by exact_mod_cast (show 0 < V.card from (by decide : 0<2^116).trans_le hn)
  let u := B*V.card/t/J; let v := B*V.card/t/K; let s := d*(V.card:ℝ)^2/t/(J*K)
  have hu : 0 < u := by dsimp [u]; positivity
  have hv : 0 < v := by dsimp [v]; positivity
  have hs : 0 < s := by dsimp [s]; positivity
  have H : RatioGeometry Good L R F N u v s := ratioGeometry_good hp hL hR E k hl hr hgeo
  have hratio : u*v/s=B^2/(d*t) := by dsimp [u,v,s]; field_simp
  have hscale : s=d*(V.card:ℝ)^2/(t*gain) := by dsimp [s]; rw [hgain,div_div]
  have hpre := combined_graph_cost H (Finset.Subset.refl Good) hu hv hs (Or.inl rfl)
  have hclean : Clean ⊆ Good := Finset.filter_subset _ _
  have htrim (z : ℕ × ℕ) (hm : z ∈ Clean) (hc : (N z).1*(N z).2 ≤ 2^54) :
      F z.1≠(1,1) ∧ F z.2≠(1,1) := (Finset.mem_filter.mp hm).2.resolve_left hc.not_gt
  have hfinal := combined_graph_cost H hclean hu hv hs (Or.inr ⟨rfl,htrim⟩)
  rw [hratio,hscale] at hpre hfinal
  rw [one_mul] at hfinal
  exact operator_contradiction hn (Finset.card_le_card (hL.trans Finset.sdiff_subset))
    (Finset.card_le_card (hR.trans Finset.sdiff_subset)) (show G.Nonempty from ⟨z,hz⟩) Finset.inter_subset_right
    (Finset.filter_subset _ G : Good ⊆ G) hclean (removed_unit_edges H) (by change 0 < gain; rw [hgain]; exact mul_pos hJ hK) hd ht
    hquality hcert hbudget hpre hfinal

end LonelyRunner
