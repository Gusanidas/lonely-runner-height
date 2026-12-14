module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Dist
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum

@[expose] public section

namespace LonelyRunner

/-- The subgraph induced by restricting the two copies of the vertex set. -/
def rectangleEdges (E : Finset (ℕ × ℕ)) (L R : Finset ℕ) := E ∩ (L ×ˢ R)

def constantValuation (L : Finset ℕ) (p : ℕ) : Prop :=
  ∀ x ∈ L, ∀ y ∈ L, x.factorization p = y.factorization p

def vertex (L : Finset ℕ) := if h : L.Nonempty then L.min' h else 0
private theorem vertex_mem {L : Finset ℕ} (h : L.Nonempty) : vertex L ∈ L := by simpa [vertex,h] using L.min'_mem h

noncomputable def primeGain (L R : Finset ℕ) (p : ℕ) : ℕ := by
  classical
  exact if constantValuation L p ∧ constantValuation R p then
    p ^ Nat.dist ((vertex L).factorization p) ((vertex R).factorization p) else 1

/-- All primes already constant on both sides may be fixed in the quality maximization. -/
noncomputable def valuationGain (P L R : Finset ℕ) := ∏ p ∈ P, primeGain L R p

open scoped Classical in
/-- The selected rectangle's gain factors into the two oriented fixed-prime parts. -/
theorem valuationGain_fixed_parts (P L R : Finset ℕ) {u v : ℕ} (hu : u ∈ L) (hv : v ∈ R) :
    let F := P.filter (fun p => constantValuation L p ∧ constantValuation R p)
    valuationGain P L R =
      (∏ p ∈ F, p^(u.factorization p-v.factorization p))*
      (∏ p ∈ F, p^(v.factorization p-u.factorization p)) := by
  classical
  dsimp only
  rw [← Finset.prod_mul_distrib]
  unfold valuationGain
  symm
  apply (Finset.prod_congr rfl ?_).trans (Finset.prod_subset (Finset.filter_subset _ P) ?_)
  · intro p hp
    obtain ⟨hl,hr⟩ := (Finset.mem_filter.mp hp).2
    rw [← pow_add]
    simp only [primeGain,hl,hr,and_self,ite_true]
    rw [hl _ (vertex_mem ⟨u,hu⟩) u hu,hr _ (vertex_mem ⟨v,hv⟩) v hv]
    rfl
  · intro p hp hpf
    have H : ¬(constantValuation L p ∧ constantValuation R p) := fun h => hpf (Finset.mem_filter.mpr ⟨hp,h⟩)
    simp [primeGain,H]

private theorem primeGain_pos {L R : Finset ℕ} {p : ℕ} (hp : 0 < p) : 0 < primeGain L R p := by
  unfold primeGain; split <;> positivity

private theorem gain_pos {P : Finset ℕ} (hP : ∀ p ∈ P, 0 < p) (L R : Finset ℕ) :
    0 < valuationGain P L R := Finset.prod_pos fun p hp => primeGain_pos (hP p hp)

private theorem primeGain_mono {L R U T : Finset ℕ} (hU : U ⊆ L) (hT : T ⊆ R)
    (hu : U.Nonempty) (ht : T.Nonempty) {p : ℕ} (hp : 0 < p) : primeGain L R p ≤ primeGain U T p := by
  classical
  by_cases h : constantValuation L p ∧ constantValuation R p
  · have hs : constantValuation U p ∧ constantValuation T p :=
      ⟨fun x hx y hy => h.1 x (hU hx) y (hU hy), fun x hx y hy => h.2 x (hT hx) y (hT hy)⟩
    simp only [primeGain, h,hs]
    rw [h.1 _ (vertex_mem (hu.mono hU)) _ (hU (vertex_mem hu)),
      h.2 _ (vertex_mem (ht.mono hT)) _ (hT (vertex_mem ht))]
  · rw [show primeGain L R p = 1 by simp [primeGain,h]]; exact primeGain_pos hp

private theorem valuationGain_mono {P L R U T : Finset ℕ} (hP : ∀ p ∈ P, 0 < p)
    (hU : U ⊆ L) (hT : T ⊆ R) (hu : U.Nonempty) (ht : T.Nonempty) :
    valuationGain P L R ≤ valuationGain P U T :=
  Finset.prod_le_prod fun _ hp => primeGain_mono hU hT hu ht (hP _ hp)

private theorem valuationGain_fix {P L R U T : Finset ℕ} (hP : ∀ p ∈ P, 0 < p)
    (hU : U ⊆ L) (hT : T ⊆ R) (hu : U.Nonempty) (ht : T.Nonempty) {p i j : ℕ} (hp : p ∈ P)
    (hunfixed : ¬(constantValuation L p ∧ constantValuation R p))
    (hi : ∀ x ∈ U, x.factorization p = i) (hj : ∀ y ∈ T, y.factorization p = j) :
    valuationGain P L R * p^Nat.dist i j ≤ valuationGain P U T := by
  classical
  have hfree : primeGain L R p = 1 := by simp [primeGain,hunfixed]
  have hfixed : primeGain U T p = p^Nat.dist i j := by
    have H : constantValuation U p ∧ constantValuation T p :=
      ⟨fun x hx y hy => (hi _ hx).trans (hi _ hy).symm, fun x hx y hy => (hj _ hx).trans (hj _ hy).symm⟩
    simp [primeGain,H,hi _ (vertex_mem hu),hj _ (vertex_mem ht)]
  have hrest := valuationGain_mono (P := P.erase p) (fun q hq => hP _ (Finset.mem_of_mem_erase hq)) hU hT hu ht
  unfold valuationGain at hrest ⊢
  rw [← Finset.prod_erase_mul _ _ hp, ← Finset.prod_erase_mul _ (primeGain U T) hp, hfree,hfixed,mul_one]
  exact Nat.mul_le_mul_right _ hrest

/-- The eleventh power of R3's quality, up to a common factor. Clearing the
fractional exponents leaves the integer powers 40, 28, and 11. -/
noncomputable def rectangleQuality (P : Finset ℕ) (E : Finset (ℕ × ℕ)) (L R : Finset ℕ) : ℚ :=
  ((rectangleEdges E L R).card : ℚ)^40 * (valuationGain P L R : ℚ)^11 /
    ((L.card:ℚ)*R.card)^28

private theorem rectangle_nonempty {E : Finset (ℕ × ℕ)} {L R : Finset ℕ} (h : (rectangleEdges E L R).Nonempty) :
    L.Nonempty ∧ R.Nonempty := by
  obtain ⟨p,hp⟩ := h
  have H := Finset.mem_product.mp (Finset.mem_inter.mp hp).2
  exact ⟨⟨_,H.1⟩,⟨_,H.2⟩⟩

private theorem quality_positive {P : Finset ℕ} (hP : ∀ p ∈ P, 0 < p) {E L R}
    (h : (rectangleEdges E L R).Nonempty) : 0 < rectangleQuality P E L R := by
  have hL := Finset.card_pos.mpr (rectangle_nonempty h).1
  have hR := Finset.card_pos.mpr (rectangle_nonempty h).2
  have hg := gain_pos hP L R
  have he := Finset.card_pos.mpr h
  unfold rectangleQuality; positivity

private theorem quality_compare {P : Finset ℕ} (hP : ∀ p ∈ P, 0 < p) {E L R U T}
    (he : (rectangleEdges E L R).Nonempty) (hf : (rectangleEdges E U T).Nonempty)
    {m : ℕ} (hg : valuationGain P L R*m ≤ valuationGain P U T)
    (hq : rectangleQuality P E U T ≤ rectangleQuality P E L R) :
    (rectangleEdges E U T).card^40 * m^11 * (L.card*R.card)^28 ≤
      (rectangleEdges E L R).card^40 * (U.card*T.card)^28 := by
  have hL := Finset.card_pos.mpr (rectangle_nonempty he).1
  have hR := Finset.card_pos.mpr (rectangle_nonempty he).2
  have hU := Finset.card_pos.mpr (rectangle_nonempty hf).1
  have hT := Finset.card_pos.mpr (rectangle_nonempty hf).2
  unfold rectangleQuality at hq
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at hq
  have hN : (rectangleEdges E U T).card^40 * (valuationGain P U T)^11 * (L.card*R.card)^28 ≤
      (rectangleEdges E L R).card^40 * (valuationGain P L R)^11 * (U.card*T.card)^28 := by exact_mod_cast hq
  have hgm := Nat.pow_le_pow_left hg 11
  rw [mul_pow] at hgm
  apply Nat.le_of_mul_le_mul_right (c := (valuationGain P L R)^11) _ (pow_pos (gain_pos hP L R) 11)
  calc
    _ = (rectangleEdges E U T).card^40 * ((valuationGain P L R)^11*m^11) * (L.card*R.card)^28 := by ring
    _ ≤ _ := (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hgm)).trans hN
    _ = _ := by ring

/-- A maximizing restriction controls every vertex rectangle, and gains the
full prime-power factor when a previously unfixed prime is made constant. -/
theorem valuation_graph_selection (V P : Finset ℕ) (hP : ∀ p ∈ P, 0 < p)
    (E : Finset (ℕ × ℕ)) (hE : (rectangleEdges E V V).Nonempty) :
    ∃ L ⊆ V, ∃ R ⊆ V, (rectangleEdges E L R).Nonempty ∧ rectangleQuality P E V V ≤ rectangleQuality P E L R ∧
      ∀ U ⊆ L, ∀ T ⊆ R,
        ((rectangleEdges E U T).card^40 * (L.card*R.card)^28 ≤ (rectangleEdges E L R).card^40 * (U.card*T.card)^28) ∧
        ∀ p ∈ P, ¬(constantValuation L p ∧ constantValuation R p) → ∀ i j,
          (∀ x ∈ U, x.factorization p = i) → (∀ y ∈ T, y.factorization p = j) →
          (rectangleEdges E U T).card^40 * (p^Nat.dist i j)^11 * (L.card*R.card)^28 ≤
            (rectangleEdges E L R).card^40 * (U.card*T.card)^28 := by
  classical
  let candidates := V.powerset ×ˢ V.powerset
  have hVV : (V,V) ∈ candidates := Finset.mem_product.mpr ⟨Finset.mem_powerset_self _,Finset.mem_powerset_self _⟩
  obtain ⟨⟨L,R⟩,hmem,hmax⟩ := candidates.exists_max_image (fun z => rectangleQuality P E z.1 z.2) ⟨_,hVV⟩
  obtain ⟨hL,hR⟩ := Finset.mem_product.mp hmem
  have hLV := Finset.mem_powerset.mp hL
  have hRV := Finset.mem_powerset.mp hR
  have hq := hmax _ hVV
  have hpos := (quality_positive hP hE).trans_le hq
  have he : (rectangleEdges E L R).Nonempty := by
    by_contra! h; simp [rectangleQuality,h] at hpos
  refine ⟨L,hLV,R,hRV,he,hq,?_⟩
  intro U hU T hT
  by_cases h : (rectangleEdges E U T).Nonempty
  · have hq' := hmax (U,T) (Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (hU.trans hLV),Finset.mem_powerset.mpr (hT.trans hRV)⟩)
    obtain ⟨hu,ht⟩ := rectangle_nonempty h
    constructor
    · simpa using quality_compare hP he h (m := 1) (by simpa using valuationGain_mono hP hU hT hu ht) hq'
    · intro p hp hfree i j hi hj
      exact quality_compare hP he h (valuationGain_fix hP hU hT hu ht hp hfree hi hj) hq'
  · have hz := Finset.not_nonempty_iff_eq_empty.mp h
    simp [hz]

end LonelyRunner
