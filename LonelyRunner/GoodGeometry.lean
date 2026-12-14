module

public import LonelyRunner.RatioGraph
public import LonelyRunner.GoodEdges

@[expose] public section

namespace LonelyRunner
open Finset
open scoped Classical

theorem ratioGeometry_good {V L R : Finset ℕ} (hp : ∀ u ∈ V,0 < u)
    (hL : L ⊆ V \ hasClosePredecessor V (2^109)) (hR : R ⊆ V \ hasClosePredecessor V (2^109))
    (E : SpeedEdges) (k : ℕ → ℕ) {l r : ℕ} (hl : l ∈ L) (hr : r ∈ R) {B D : ℝ}
    (hgeo : ∀ z ∈ E, ((z.1/z.1.gcd z.2:ℕ):ℝ) ≤ B ∧ ((z.2/z.2.gcd z.1:ℕ):ℝ) ≤ B ∧
      ((z.1/z.1.gcd z.2:ℕ):ℝ)*((z.2/z.2.gcd z.1:ℕ):ℝ) ≤ D) :
    let T := fixedSpeedPrimes V L R
    let J := ratioPart T l.factorization r.factorization
    let K := ratioPart T r.factorization l.factorization
    let G := goodEdges (activeSpeedPrimes V L R) k (rectangleEdges E L R)
    RatioGeometry G L R (roughFraction V L R k) (fun z => smallRatio V z.1 z.2) (B/J) (B/K) (D/(J*K)) := by
  let T := fixedSpeedPrimes V L R
  let G := goodEdges (activeSpeedPrimes V L R) k (rectangleEdges E L R)
  have he (z : ℕ × ℕ) (h : z ∈ G) := Finset.mem_filter.mp h
  have H (z : ℕ × ℕ) (h : z ∈ G) := Finset.mem_inter.mp (he z h).1
  have hu (z : ℕ × ℕ) (h : z ∈ G) := Finset.mem_product.mp (H z h).2
  refine ⟨fun z hz => (H z hz).2,fun x _ => ⟨(roughFraction_properties V L R k x).1,(roughFraction_properties V L R k x).2.1⟩,
    fun x _ => (roughFraction_properties V L R k x).2.2,fun z _ => smallRatio_properties V z.1 z.2,?_,?_⟩
  · intro z hz
    obtain ⟨hlz,hrz⟩ := hu z hz
    have hlV := (Finset.mem_sdiff.mp (hL hlz)).1; have hrV := (Finset.mem_sdiff.mp (hR hrz)).1
    obtain ⟨h₁,h₂,h₃⟩ := hgeo z (H z hz).1
    have W := (oriented_edge_budgets k (hp _ hlV) (hp _ hrV) hlV hrV hlz hrz (he z hz).2 h₁ h₂ h₃).2
    have hJ := (fixed_factors_common (V := V) hlz hl hrz hr).1
    have hK : ratioPart T z.2.factorization z.1.factorization=ratioPart T r.factorization l.factorization := by
      apply Finset.prod_congr rfl; intro p hm
      obtain ⟨hleft,hright⟩ := (Finset.mem_filter.mp hm).2
      rw [hright _ hrz _ hr,hleft _ hlz _ hl]
    simp only [T] at hK
    rw [hJ,hK] at W
    exact W
  · intro z hz z' hz' hn b hb hsmall
    exact incident_edge_separation hp hL hR k hb (H z hz).2 (H z' hz').2 hn hsmall

end LonelyRunner
