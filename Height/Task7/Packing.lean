module

public import Height.Round2
public import Mathlib.Combinatorics.Enumerative.DoubleCounting
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Finset.CastCard

public section

namespace Height.Work7

open Finset Model
open scoped Classical
noncomputable section

variable {d x n : ℕ} {b : Vec d} {U : Speeds} {γ : ℝ}

private def pairs (b : Vec d) (x : ℕ) (U : Speeds) : Finset Speeds :=
  (U.powersetCard 2).filter (Exceptional b x)

private def isolatedTriples (b : Vec d) (x : ℕ) (U : Speeds) : Finset Speeds :=
  (U.powersetCard 3).filter fun T => Exceptional b x T ∧
    ∀ e ⊆ T, e.card = 2 → ¬ Exceptional b x e

@[expose] def pairDisjoint (F : Finset Speeds) :=
  (F : Set Speeds).PairwiseDisjoint (powersetCard 2)

private lemma pairDisjoint.mono {F G : Finset Speeds} (hF : pairDisjoint F) (h : G ⊆ F) :
    pairDisjoint G := fun _ hT _ hS hne => hF (h hT) (h hS) hne

private lemma star (hU : U.card ≤ n) (hp : 0 < γ * n)
    (hP : γ * (n:ℝ)^2 / 2 ≤ (pairs b x U).card) :
    ∃ u ∈ U, ∃ A : Speeds, A ⊆ U ∧ u ∈ A ∧ γ * n ≤ A.card ∧
      ∀ v ∈ A, v ≠ u → Exceptional b x {u, v} := by
  let P := pairs b x U
  have hP' : γ * (n:ℝ)^2 / 2 ≤ P.card := hP
  have edge (e : Speeds) (he : e ∈ P) : e ⊆ U ∧ e.card = 2 ∧ Exceptional b x e := by
    simpa [P, pairs, and_assoc] using he
  have hpos : 0 < (P.card : ℝ) := by
    apply lt_of_lt_of_le _ hP'
    have hn : 0 < (n:ℝ) := by
      by_contra! h
      have hn' : (n:ℝ) = 0 := le_antisymm h (by positivity)
      simp [hn'] at hp
    nlinarith
  have hne : P.Nonempty := card_pos.mp (by exact_mod_cast hpos)
  have hUne : U.Nonempty := by
    obtain ⟨e, he⟩ := hne
    have hEdge := edge e he
    exact (card_pos.mp (by rw [hEdge.2.1]; decide) : e.Nonempty).mono hEdge.1
  obtain ⟨u, hu, hdeg⟩ : ∃ u ∈ U, γ * n ≤ ((P.filter fun e => u ∈ e).card : ℝ) := by
    by_contra! h
    have hl := card_nsmul_lt_card_nsmul_of_le_of_lt (fun (e : Speeds) (v : ℕ) => v ∈ e)
      hUne (m := (2:ℝ)) (n := γ * n)
      (fun e he => by
        have hf : U.filter (fun v => v ∈ e) = e := by
          ext v
          exact mem_filter.trans (and_iff_right_of_imp fun hv => (edge e he).1 hv)
        rw [bipartiteAbove, hf, (edge e he).2.1]
        norm_num)
      (fun v hv => h v hv)
    simp only [nsmul_eq_mul] at hl
    have hUc : (U.card : ℝ) ≤ n := by exact_mod_cast hU
    have hm := mul_le_mul_of_nonneg_right hUc hp.le
    nlinarith
  let N := U.filter fun v => v ≠ u ∧ Exceptional b x {u, v}
  have himage : P.filter (fun e => u ∈ e) = N.image (fun v => {u, v}) := by
    ext e
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨he, heu⟩
      have hE := edge e he
      obtain ⟨v, hv⟩ := card_eq_one.mp (by rw [card_erase_of_mem heu, hE.2.1])
      have hve : v ∈ e.erase u := by simp [hv]
      have hvu := (mem_erase.mp hve).1
      have hEq : {u, v} = e := by rw [← hv, insert_erase heu]
      exact ⟨v, mem_filter.mpr ⟨hE.1 (mem_of_mem_erase hve), hvu, hEq ▸ hE.2.2⟩, hEq⟩
    · rintro ⟨v, hv, rfl⟩
      simp only [N, mem_filter] at hv
      exact ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨insert_subset hu (singleton_subset_iff.mpr hv.1), by simp [Ne.symm hv.2.1]⟩,
        hv.2.2⟩, mem_insert_self _ _⟩
  let A := insert u N
  refine ⟨u, hu, A, insert_subset hu (filter_subset _ _), mem_insert_self _ _, ?_, ?_⟩
  · rw [himage] at hdeg
    exact hdeg.trans (by exact_mod_cast (card_image_le.trans (card_le_card (subset_insert u N))))
  · intro v hv hvu
    exact (mem_filter.mp ((mem_insert.mp hv).resolve_left hvu)).2.2

private lemma packing (hR : Rich b x n U γ) (hP : ((pairs b x U).card : ℝ) < γ * (n:ℝ)^2 / 2) :
    ∃ F : Finset Speeds, F ⊆ isolatedTriples b x U ∧ pairDisjoint F ∧
      γ * (n:ℝ)^2 / 6 < F.card := by
  let C := isolatedTriples b x U
  obtain ⟨F, hF, hmax⟩ := (C.powerset.filter pairDisjoint).exists_max_image card
    ⟨∅, by simp [pairDisjoint]⟩
  have hFC : F ⊆ C := mem_powerset.mp (mem_filter.mp hF).1
  have hFD : pairDisjoint F := (mem_filter.mp hF).2
  let E := F.biUnion (powersetCard 2)
  have cardT {T : Speeds} (hT : T ∈ F) : T.card = 3 :=
    (mem_powersetCard.mp (mem_filter.mp (hFC hT)).1).2
  have hE : E.card ≤ 3 * F.card := by
    calc
      _ ≤ ∑ T ∈ F, (T.powersetCard 2).card := card_biUnion_le
      _ = ∑ _ ∈ F, (3:ℕ) := sum_congr rfl fun T hT => by rw [card_powersetCard, cardT hT]; decide
      _ = _ := by simp [mul_comm]
  have hcover : ∀ T ∈ C, ∃ e ∈ E, e ⊆ T := by
    intro T hT
    by_contra! hn
    have hTd := mem_powersetCard.mp (mem_filter.mp hT).1
    have htF : T ∉ F := by
      intro ht
      obtain ⟨e, he⟩ := powersetCard_nonempty.mpr (show 2 ≤ T.card by omega)
      exact hn e (mem_biUnion.mpr ⟨T, ht, he⟩) (mem_powersetCard.mp he).1
    have hd : ∀ S ∈ F, Disjoint (T.powersetCard 2) (S.powersetCard 2) := by
      intro S hS
      rw [Finset.disjoint_left]
      intro e heT heS
      exact hn e (mem_biUnion.mpr ⟨S, hS, heS⟩) (mem_powersetCard.mp heT).1
    have hd' : pairDisjoint (insert T F) := by
      intro S hS S' hS' hn'
      rcases mem_insert.mp hS with rfl | hSF
      · exact hd S' ((mem_insert.mp hS').resolve_left (Ne.symm hn'))
      rcases mem_insert.mp hS' with rfl | hS'F
      · exact (hd S hSF).symm
      exact hFD hSF hS'F hn'
    have h := hmax _ (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hT hFC), hd'⟩)
    rw [card_insert_of_notMem htF] at h
    omega
  have hr := hR (pairs b x U ∪ E) (by
    intro e he
    rcases mem_union.mp he with he | he
    · exact mem_powersetCard.mp (mem_filter.mp he).1
    · obtain ⟨T, hT, heT⟩ := mem_biUnion.mp he
      have ⟨hsub, hcard⟩ := mem_powersetCard.mp heT
      exact ⟨hsub.trans (mem_powersetCard.mp (mem_filter.mp (hFC hT)).1).1, hcard⟩) (by
    intro I hI h₂ h₃ hExc
    by_cases ht : ∃ e ⊆ I, e.card = 2 ∧ Exceptional b x e
    · obtain ⟨e, he, hc, hx⟩ := ht
      exact ⟨e, mem_union_left _ (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨he.trans hI, hc⟩, hx⟩), he⟩
    · push Not at ht
      have hcard : I.card = 3 := by
        by_contra h
        exact ht I (Subset.rfl) (by omega) hExc
      obtain ⟨e, he, heI⟩ := hcover I (mem_filter.mpr
        ⟨mem_powersetCard.mpr ⟨hI, hcard⟩, hExc, ht⟩)
      exact ⟨e, mem_union_right _ he, heI⟩)
  have hu := (card_union_le (pairs b x U) E).trans (Nat.add_le_add_left hE _)
  have hu' : ((pairs b x U ∪ E).card : ℝ) ≤ (pairs b x U).card + 3 * (F.card : ℝ) := by
    exact_mod_cast hu
  exact ⟨F, hFC, hFD, by linarith⟩

/-- Maximize the number of surviving triples minus the cost of retained vertices.
Erasing a low-degree vertex would strictly improve this score. -/
private lemma core {F : Finset Speeds} (hU : U.card ≤ n) (hγ : 0 < γ)
    (hF : ∀ T ∈ F, T ⊆ U) (hcard : γ * (n:ℝ)^2 / 6 < F.card) :
    ∃ A ⊆ U, ∃ G ⊆ F,
      (∀ T ∈ G, T ⊆ A) ∧ γ * (n:ℝ)^2 / 12 < G.card ∧
      ∀ v ∈ A, γ * n / 12 ≤ ((G.filter fun T => v ∈ T).card : ℝ) := by
  let k := γ * (n:ℝ) / 12
  let induced := fun A : Speeds => F.filter fun T => T ⊆ A
  let score := fun A : Speeds => ((induced A).card : ℝ) - k * A.card
  obtain ⟨A, hA, hmax⟩ := U.powerset.exists_max_image score ⟨U, mem_powerset_self _⟩
  let G := induced A
  have hAU := mem_powerset.mp hA
  have h₁ : induced U = F := filter_eq_self.mpr hF
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have h₂ := hmax U (mem_powerset_self _)
  simp only [score, h₁] at h₂
  have h₃ : k * (U.card : ℝ) ≤ k * n := mul_le_mul_of_nonneg_left (by exact_mod_cast hU) hk
  have h₄ : 0 ≤ k * (A.card : ℝ) := by positivity
  refine ⟨A, hAU, G, filter_subset _ _, fun T hT => (mem_filter.mp hT).2,
    by change _ < ((induced A).card : ℝ); dsimp [k] at h₂ h₃ h₄; nlinarith, ?_⟩
  intro v hv
  have he := hmax (A.erase v) (mem_powerset.mpr ((erase_subset _ _).trans hAU))
  have hrest : induced (A.erase v) = G.filter (fun T => v ∉ T) := by
    ext T
    simp only [induced, G, mem_filter]
    constructor
    · rintro ⟨hTF, hT⟩
      exact ⟨⟨hTF, hT.trans (erase_subset _ _)⟩, fun hvT => (mem_erase.mp (hT hvT)).1 rfl⟩
    · rintro ⟨⟨hTF, hT⟩, hvT⟩
      exact ⟨hTF, fun w hw => mem_erase.mpr ⟨fun e => hvT (e ▸ hw), hT hw⟩⟩
  have hsplit : ((G.filter fun T => v ∈ T).card : ℝ) +
      ((G.filter fun T => v ∉ T).card : ℝ) = G.card := by
    exact_mod_cast G.card_filter_add_card_filter_not (fun T => v ∈ T)
  change (((induced (A.erase v)).card : ℝ) - k * (A.erase v).card) ≤ (G.card : ℝ) - k * A.card at he
  rw [hrest, cast_card_erase_of_mem hv, mul_sub, mul_one] at he
  change k ≤ _
  linarith

/-- Richness supplies either a large star or a pair-disjoint triple system
with enough vertices and minimum incident degree. -/
lemma rich_system (hR : Rich b x n U γ) (hU : U.card ≤ n) (hn : 0 < n)
    (hγ : 0 < γ) (hsmall : γ ≤ 1/2) :
    (∃ u ∈ U, ∃ A : Speeds, A ⊆ U ∧ u ∈ A ∧ γ * n ≤ A.card ∧
      ∀ v ∈ A, v ≠ u → Exceptional b x {u, v}) ∨
    ∃ A ⊆ U, ∃ G : Finset Speeds, γ * n ≤ A.card ∧
      (∀ T ∈ G, T ⊆ A ∧ T.card = 3 ∧ Exceptional b x T ∧
        ∀ e ⊆ T, e.card = 2 → ¬ Exceptional b x e) ∧
      (∀ v ∈ A, γ * n / 12 ≤ ((G.filter fun T => v ∈ T).card : ℝ)) ∧
      pairDisjoint G := by
  have hp : 0 < γ * (n:ℝ) := mul_pos hγ (by exact_mod_cast hn)
  by_cases hP : γ * (n:ℝ)^2 / 2 ≤ (pairs b x U).card
  · exact Or.inl (star hU hp hP)
  obtain ⟨F, hFC, hFD, hsize⟩ := packing hR (lt_of_not_ge hP)
  have ht {T : Speeds} (hT : T ∈ F) : T ⊆ U ∧ T.card = 3 ∧ Exceptional b x T ∧
      ∀ e ⊆ T, e.card = 2 → ¬ Exceptional b x e := by
    simpa [isolatedTriples, and_assoc] using hFC hT
  obtain ⟨A, hAU, G, hGF, hGA, hg, hdeg⟩ := core hU hγ (fun T hT => (ht hT).1) hsize
  have hD := hFD.mono hGF
  have hE : (G.biUnion (powersetCard 2)).card = 3 * G.card := by
    rw [card_biUnion hD]
    calc
      _ = ∑ _ ∈ G, (3:ℕ) := sum_congr rfl fun T hT => by
        rw [card_powersetCard, (ht (hGF hT)).2.1]; decide
      _ = _ := by simp [mul_comm]
  have hupper : 3 * G.card ≤ A.card.choose 2 := by
    rw [← hE, ← card_powersetCard]
    exact card_le_card (fun e he => by
      obtain ⟨T, hT, heT⟩ := mem_biUnion.mp he
      obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp heT
      exact mem_powersetCard.mpr ⟨hsub.trans (hGA T hT), hcard⟩)
  have hupper' : 3 * (G.card : ℝ) ≤ (A.card.choose 2 : ℝ) := by exact_mod_cast hupper
  have hc := Nat.choose_le_pow_div (α := ℝ) 2 A.card
  norm_num at hc
  have hA : γ * n ≤ (A.card : ℝ) := by
    apply le_of_sq_le_sq _ (by positivity)
    have hγ' := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ γ * (n:ℝ)^2 by positivity)
    calc
      (γ * (n:ℝ))^2 = γ * (γ * (n:ℝ)^2) := by ring
      _ ≤ 1/2 * (γ * (n:ℝ)^2) := hγ'
      _ ≤ (A.card : ℝ)^2 := by linarith
  exact Or.inr ⟨A, hAU, G, hA, fun T hT => ⟨hGA T hT, (ht (hGF hT)).2⟩, hdeg, hD⟩

end
end Height.Work7
