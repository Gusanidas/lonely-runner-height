module

public import LonelyRunner.ValuationConcentration
public import LonelyRunner.ValuationLaw

@[expose] public section

namespace LonelyRunner

open Finset

noncomputable def primeDecay (p : ℕ) : ℝ := (p:ℝ)^(-(11/12):ℝ)

private theorem decay_pos {p : ℕ} (hp : 0 < p) : 0 < primeDecay p :=
  Real.rpow_pos_of_pos (by exact_mod_cast hp) _

private theorem decay_small {p : ℕ} (hp : 1270 < p) : primeDecay p < 1/16 := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast (by omega : 0 < p)
  have hp1 : (1:ℝ) ≤ p := by linarith only [show (1270:ℝ) < p by exact_mod_cast hp]
  have hsqrt : 16 < Real.sqrt (p:ℝ) := by
    nlinarith only [Real.sq_sqrt hp0.le,Real.sqrt_nonneg (p:ℝ),show (1270:ℝ)<p by exact_mod_cast hp]
  have H := Real.rpow_le_rpow_of_exponent_le hp1 (by norm_num : (1/2:ℝ) ≤ 11/12)
  rw [← Real.sqrt_eq_rpow] at H
  unfold primeDecay; rw [Real.rpow_neg hp0.le,one_div]; exact (inv_lt_inv₀ (Real.rpow_pos_of_pos hp0 _) (by norm_num : (0:ℝ) < 16)).mpr (hsqrt.trans_le H)

theorem valuation_cell_decay {p : ℕ} (hp : 0 < p) {E : Finset (ℕ × ℕ)} {L R : Finset ℕ}
    (he : (rectangleEdges E L R).Nonempty)
    (hfix : ∀ U ⊆ L, ∀ T ⊆ R, ∀ i j, (∀ x ∈ U,x.factorization p=i) → (∀ y ∈ T,y.factorization p=j) →
      (rectangleEdges E U T).card^40*(p^Nat.dist i j)^11*(L.card*R.card)^28 ≤
        (rectangleEdges E L R).card^40*(U.card*T.card)^28)
    (i j : ℕ) : edgeMass p E L R i j ≤ (vertexMass p L i*vertexMass p R j)^(7/10:ℝ)*
        ((primeDecay p)^(3/10:ℝ))^Nat.dist i j := by
  obtain ⟨e,he'⟩ := he
  have H := Finset.mem_product.mp (Finset.mem_inter.mp he').2
  have H' := hfix (valuationFiber p L i) (Finset.filter_subset _ _) (valuationFiber p R j) (Finset.filter_subset _ _) i j
    (fun _ hx => (Finset.mem_filter.mp hx).2) (fun _ hy => (Finset.mem_filter.mp hy).2)
  have hprob := valuation_probability_bound (Finset.card_pos.mpr ⟨e,he'⟩) (Finset.card_pos.mpr ⟨_,H.1⟩)
    (Finset.card_pos.mpr ⟨_,H.2⟩) (pow_pos hp _) H'
  have hp0 : (0:ℝ) ≤ p := Nat.cast_nonneg _
  rw [Nat.cast_pow,← Real.rpow_natCast_mul hp0] at hprob
  apply hprob.trans_eq; rw [div_eq_mul_inv,← Real.rpow_neg hp0]; congr 1
  unfold primeDecay
  rw [← Real.rpow_mul hp0,← Real.rpow_mul_natCast hp0]; congr 1; ring

/-- A maximizing graph supplies a reference level for each large unfixed prime.
The reference has a controlled missing vertex mass and bounds both discarded edge costs. -/
theorem prime_reference {p : ℕ} (hp : 1270 < p) {E : Finset (ℕ × ℕ)} {L R : Finset ℕ}
    (he : (rectangleEdges E L R).Nonempty)
    (hfree : ∀ U ⊆ L, ∀ T ⊆ R, (rectangleEdges E U T).card^40*(L.card*R.card)^28 ≤
      (rectangleEdges E L R).card^40*(U.card*T.card)^28)
    (hfix : ∀ U ⊆ L, ∀ T ⊆ R, ∀ i j, (∀ x ∈ U,x.factorization p=i) → (∀ y ∈ T,y.factorization p=j) →
      (rectangleEdges E U T).card^40*(p^Nat.dist i j)^11*(L.card*R.card)^28 ≤
        (rectangleEdges E L R).card^40*(U.card*T.card)^28) :
    let S := valuationLevels p L R
    let x := primeDecay p
    ∃ k ∈ S, let t := 1-(vertexMass p L k+vertexMass p R k)/2
      let out := ∑ i ∈ S.erase k,∑ j ∈ S.erase k,edgeMass p E L R i j
      0 ≤ t ∧ t ≤ 1 ∧
      t ≤ 1-(1-(2*Real.sqrt x/(1-Real.sqrt x))^(6/10:ℝ))^(5/2:ℝ) ∧
      (∀ T, t ≤ T → 0 < 14/10-4/10*T-T^(4/10:ℝ) →
        t ≤ (2*(2*x/(1-x))^(3/10:ℝ)/(14/10-4/10*T-T^(4/10:ℝ)))^(10/3:ℝ)) ∧
      out ≤ t^(14/10:ℝ) ∧ ((rectangleEdges E L R).card/((L.card:ℝ)*R.card))*out ≤ t^2 := by
  let S := valuationLevels p L R
  let a := vertexMass p L
  let b := vertexMass p R
  let m := edgeMass p E L R
  let x := primeDecay p
  let h := (2*x/(1-x))^(3/10:ℝ)
  let c := (2*Real.sqrt x/(1-Real.sqrt x))^(6/10:ℝ)
  obtain ⟨e,he'⟩ := he
  have H := Finset.mem_product.mp (Finset.mem_inter.mp he').2
  have hl (n : ℕ) (hn : n ∈ L) : n.factorization p ∈ S := Finset.mem_image_of_mem _ (mem_union_left R hn)
  have hr (n : ℕ) (hn : n ∈ R) : n.factorization p ∈ S := Finset.mem_image_of_mem _ (mem_union_right L hn)
  have hA := vertexMass_sum ⟨e.1,H.1⟩ hl
  have hB := vertexMass_sum ⟨e.2,H.2⟩ hr
  have hM := edgeMass_sum (p := p) ⟨e,he'⟩
  have hm := valuation_cell_decay (by omega : 0 < p) ⟨e,he'⟩ hfix
  have hxf : 0 < x := decay_pos (by omega)
  have hxsmall : x < 1/16 := decay_small hp
  have hx1 : x < 1 := by linarith
  have hh0 : 0 ≤ h := Real.rpow_nonneg (div_nonneg (by positivity) (sub_nonneg.mpr hx1.le)) _
  have hh1 : h ≤ 1 := Real.rpow_le_one (div_nonneg (by positivity) (sub_nonneg.mpr hx1.le))
    ((div_le_one (sub_pos.mpr hx1)).mpr (by linarith)) (by norm_num)
  have hxs : 0 ≤ Real.sqrt x := Real.sqrt_nonneg _
  have hxs' : Real.sqrt x < 1/3 := by nlinarith only [Real.sq_sqrt hxf.le,hxsmall,hxs]
  have hc : c ≤ 1 := Real.rpow_le_one (div_nonneg (by positivity) (by linarith))
    ((div_le_one (by linarith : 0 < 1-Real.sqrt x)).mpr (by linarith)) (by norm_num)
  obtain ⟨k,hk,hmax⟩ := S.exists_max_image (fun i => a i*b i) ⟨_,hl _ H.1⟩
  let t := 1-(a k+b k)/2
  have hpa := vertexMass_nonneg p L k; have hpb := vertexMass_nonneg p R k
  have ha1 := (Finset.single_le_sum (fun i (_ : i ∈ S) => vertexMass_nonneg p L i) hk).trans_eq hA
  have hb1 := (Finset.single_le_sum (fun i (_ : i ∈ S) => vertexMass_nonneg p R i) hk).trans_eq hB
  have ht : 0 ≤ t := by dsimp [t,a,b]; linarith
  have ht1 : t ≤ 1 := by dsimp [t,a,b]; linarith
  have ho := valuation_outside_bounds (p := p) (k := k) ⟨e,he'⟩ hfree
  have seed := valuation_seed S a b m (fun i _ => vertexMass_nonneg _ _ i) (fun i _ => vertexMass_nonneg _ _ i)
    hA hB hM hxf hx1 (fun i _ j _ => hm i j) k hk hmax
  have hseed : 1-c ≤ (1-t)^(4/10:ℝ) := by
    change 1 ≤ ((a k+b k)/2)^(4/10:ℝ)+c at seed
    have H : 1-t=(a k+b k)/2 := by dsimp [t]; ring
    rw [H]; linarith
  have hs' := Real.rpow_le_rpow (sub_nonneg.mpr hc) hseed (by norm_num : (0:ℝ) ≤ 5/2)
  rw [← Real.rpow_mul (sub_nonneg.mpr ht1),show (4/10:ℝ)*(5/2)=1 by norm_num,Real.rpow_one] at hs'
  have four := valuation_four_cells S a b m (fun i _ => vertexMass_nonneg _ _ i) (fun i _ => vertexMass_nonneg _ _ i)
    hA hB hM hxf.le hx1 hh1 (fun i _ j _ => hm i j) k hk ho.1
  have hprod : (1-a k)*(1-b k) ≤ t^2 := by dsimp [t]; nlinarith only [sq_nonneg (a k-b k)]
  refine ⟨k,hk,ht,ht1,?_,fun T hT hden => concentration_iteration ht ht1 hT hh0 hden four,?_,ho.2.trans hprod⟩
  · change t ≤ 1-(1-c)^(5/2:ℝ); linarith only [hs']
  · apply ho.1.trans
    have H := Real.rpow_le_rpow (mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hb1)) hprod (by norm_num : (0:ℝ) ≤ 7/10)
    rw [← Real.rpow_natCast_mul ht] at H
    exact H.trans_eq (by congr 1; norm_num)

end LonelyRunner
