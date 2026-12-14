module

public import LonelyRunner.PrimeBudgets
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace LonelyRunner

open Finset

/-- Edges for which each active large prime hits its common reference on at least one side. -/
def goodEdges (P : Finset ℕ) (k : ℕ → ℕ) (G : Finset (ℕ × ℕ)) :=
  G.filter (fun z => ∀ p ∈ P, z.1.factorization p=k p ∨ z.2.factorization p=k p)

private def badAt (G : Finset (ℕ × ℕ)) (p k : ℕ) :=
  G.filter (fun z => z.1.factorization p ≠ k ∧ z.2.factorization p ≠ k)

private theorem bad_sum {p k : ℕ} (E : Finset (ℕ × ℕ)) (L R : Finset ℕ) :
    let S := (valuationLevels p L R).erase k
    (∑ i ∈ S,∑ j ∈ S,edgeMass p E L R i j) =
      (badAt (rectangleEdges E L R) p k).card/((rectangleEdges E L R).card:ℝ) := by
  dsimp only; rw [edgeMass_sum_cells]
  apply congrArg (fun A : Finset (ℕ × ℕ) => (A.card:ℝ)/((rectangleEdges E L R).card:ℝ))
  ext z
  simp only [rectangleEdges,badAt,Finset.mem_inter,Finset.mem_product,Finset.mem_filter,Finset.mem_erase]
  constructor
  · intro h; exact ⟨⟨h.1,h.2.1.1,h.2.2.1⟩,h.2.1.2.1,h.2.2.2.1⟩
  · rintro ⟨⟨he,hL,hR⟩,hl,hr⟩
    exact ⟨he,⟨hL,hl,Finset.mem_image_of_mem _ (mem_union_left R hL)⟩,hR,hr,
      Finset.mem_image_of_mem _ (mem_union_right L hR)⟩

private theorem same_density (b g s : ℝ) (hg : g≠0) : b/s=(g/s)*(b/g) := by
  rw [div_mul_div_comm,mul_comm s g,mul_comm g b,mul_comm g s]
  exact (mul_div_mul_right b s hg).symm

private theorem sum_band_min (P : Finset ℕ) (t d : ℕ → ℝ) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hp : ∀ p ∈ P,p.Prime ∧ 1270 < p) (ht : ∀ p ∈ P, FeasibleMissing p (t p))
    (hd : ∀ p ∈ P,d p ≤ ρ*(t p)^(14/10:ℝ) ∧ d p ≤ (t p)^2) :
    (∑ p ∈ P,d p) ≤ discardedEnvelope ρ := by
  have hsum (i : Fin 5) : (∑ p ∈ P.filter (fun p => primeBandId p=i),d p) ≤ min (((bandCost i).1:ℝ)*ρ) ((bandCost i).2:ℝ) := by
    have H := prime_band_totals P t hp ht i
    apply le_min
    · have h := Finset.sum_le_sum (s := P.filter (fun p => primeBandId p=i)) (fun p hm => (hd p (Finset.mem_filter.mp hm).1).1)
      rw [← Finset.mul_sum] at h; exact h.trans ((mul_le_mul_of_nonneg_left H.1 hρ).trans_eq (mul_comm _ _))
    · exact (Finset.sum_le_sum (fun p hm => (hd p (Finset.mem_filter.mp hm).1).2)).trans H.2
  have H := Finset.sum_le_sum (s := (Finset.univ:Finset (Fin 5))) (fun i _ => hsum i)
  rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)] at H
  exact H.trans_eq (Fin.sum_univ_fun_getElem primeCostBands (fun uv => min ((uv.1:ℝ)*ρ) (uv.2:ℝ)))

/-- The selected graph loses at most the five-band envelope when all bad prime cells are deleted. -/
theorem good_edges_budget (P : Finset ℕ) (E : Finset (ℕ × ℕ)) (L R : Finset ℕ)
    (hp : ∀ p ∈ P,p.Prime ∧ 1270 < p) (he : (rectangleEdges E L R).Nonempty)
    (hfree : ∀ U ⊆ L,∀ T ⊆ R,(rectangleEdges E U T).card^40*(L.card*R.card)^28 ≤
      (rectangleEdges E L R).card^40*(U.card*T.card)^28)
    (hfix : ∀ p ∈ P,∀ U ⊆ L,∀ T ⊆ R,∀ i j,(∀ x ∈ U,x.factorization p=i) → (∀ y ∈ T,y.factorization p=j) →
      (rectangleEdges E U T).card^40*(p^Nat.dist i j)^11*(L.card*R.card)^28 ≤ (rectangleEdges E L R).card^40*(U.card*T.card)^28) :
    ∃ k : ℕ → ℕ, let G := rectangleEdges E L R
      let ρ := G.card/((L.card:ℝ)*R.card)
      ((G \ goodEdges P k G).card:ℝ)/((L.card:ℝ)*R.card) ≤ discardedEnvelope ρ := by
  classical
  let G := rectangleEdges E L R
  let size : ℝ := (L.card:ℝ)*R.card
  let ρ := (G.card:ℝ)/size
  have hG : (0:ℝ) < G.card := by exact_mod_cast Finset.card_pos.mpr he
  have hsize : 0 < size := by
    obtain ⟨e,he⟩ := he; have H := Finset.mem_product.mp (Finset.mem_inter.mp he).2
    exact mul_pos (by exact_mod_cast Finset.card_pos.mpr (show L.Nonempty from ⟨_,H.1⟩))
      (by exact_mod_cast Finset.card_pos.mpr (show R.Nonempty from ⟨_,H.2⟩))
  have witness (p : ℕ) (hm : p ∈ P) := prime_reference (hp p hm).2 he hfree (hfix p hm)
  let k (p : ℕ) := if hm : p ∈ P then (witness p hm).choose else 0
  let t (p : ℕ) := 1-(vertexMass p L (k p)+vertexMass p R (k p))/2
  let d (p : ℕ) := ((badAt G p (k p)).card:ℝ)/size
  have H (p : ℕ) (hm : p ∈ P) : FeasibleMissing p (t p) ∧
      (d p ≤ ρ*(t p)^(14/10:ℝ) ∧ d p ≤ (t p)^2) := by
    have hw := (witness p hm).choose_spec.2
    have hk : (witness p hm).choose=k p := by simp [k,hm]
    rw [hk] at hw
    obtain ⟨h0,_,hs,hi,hr,ha⟩ := hw
    have identity : d p = ρ * (((badAt G p (k p)).card:ℝ)/(G.card:ℝ)) :=
      same_density _ _ _ hG.ne'
    rw [bad_sum E L R] at hr ha
    exact ⟨⟨h0,hs,hi⟩,identity.le.trans (mul_le_mul_of_nonneg_left hr (div_nonneg hG.le hsize.le)),identity.le.trans ha⟩
  have HD := sum_band_min P t d ρ (div_nonneg hG.le hsize.le) hp (fun p hm => (H p hm).1) (fun p hm => (H p hm).2)
  have heq : G \ goodEdges P k G = P.biUnion (fun p => badAt G p (k p)) := by
    ext z; simp only [Finset.mem_sdiff,goodEdges,badAt,Finset.mem_filter,Finset.mem_biUnion,not_and,not_forall,not_or]
    tauto
  have hcard := Finset.card_biUnion_le (s := P) (t := fun p => badAt G p (k p))
  refine ⟨k,?_⟩
  change ((G \ goodEdges P k G).card:ℝ)/size ≤ discardedEnvelope ρ
  rw [heq]; apply le_trans _ HD
  dsimp only [d]; rw [← Finset.sum_div,← Nat.cast_sum]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) hsize.le

end LonelyRunner
