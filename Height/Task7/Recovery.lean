module

public import Height.Task7.Representation
public import Height.Task7.Packing
public import Height.Task3.Main

public section
namespace Height.Work7

open Finset Model
open scoped Classical
noncomputable section

variable {d x n : ℕ} {b : Vec d} {U B : Speeds} {γ : ℝ}

lemma adjoin_singles {A : Speeds} (hx : 4 ≤ x) (hB : Represents B b x)
    (hA : ∀ v ∈ A, Exceptional b x {v}) :
    ∃ b' : Vec d, Represents (B ∪ A) b' (x^128) := by
  let g : Vec 0 := 0
  have h := adjoin hB update_mono g (fun i => Fin.elim0 i) (A := A) (y := x^128) (by
    intro v hv
    obtain ⟨a, c, ha, hb, hc, he⟩ := hA v hv
    have hn : a v ≠ 0 := by simpa using ha
    have hbound : (a v).natAbs ≤ 2^(x^114) := hb v (mem_singleton_self _)
    obtain ⟨w, hsize, hw⟩ := normalize_denominator c b (a v) hn (by simpa using he)
    refine ⟨(a v).natAbs, w, 0, Int.natAbs_pos.mpr hn,
      hbound.trans (relation_le_update hx), hsize ▸ hc.trans (relation_le_update hx),
      Work2.size_le.mpr (fun i => Fin.elim0 i), ?_⟩
    simpa [dot] using hw)
  exact ⟨_, h⟩

private lemma dot_scale (s : ℤ) (a b : Vec d) :
    dot (fun i => s * a i) b = s * dot a b := by
  simp [dot, mul_sum, mul_assoc]

private lemma adjoin_star {A : Speeds} {u : ℕ} (hx : 4 ≤ x)
    (hB : Represents B b x) (hu : u ∈ A)
    (hs : ∀ v ∈ A, v ≠ u → Exceptional b x {u,v})
    (hn : ∀ v ∈ A, ¬ Exceptional b x {v}) :
    Represents (B ∪ A) (Fin.append b (fun _ : Fin 1 => (u:ℤ))) (x^128) := by
  let g : Vec 1 := fun _ => (u:ℤ)
  apply adjoin hB update_mono g (fun _ => ⟨u, hu, rfl⟩)
  intro v hv
  by_cases he : v = u
  · subst v
    have h₁ : 1 ≤ (2:ℕ)^(x^128) := Nat.one_le_pow _ _ (by decide)
    refine ⟨1, 0, 1, le_rfl, h₁, Work2.size_le.mpr (by simp),
      Work2.size_le.mpr (by simpa using fun _ : Fin 1 => h₁), ?_⟩
    simp [g, dot]
  have hmin : ∀ w ∈ ({u,v} : Speeds), ¬ Exceptional b x (({u,v} : Speeds).erase w) := by
    intro w hw
    rcases mem_insert.mp hw with hwu | hw
    · subst w
      have eq : ({u,v} : Speeds).erase u = {v} := by ext t; simp only [mem_erase, mem_insert, mem_singleton]; grind
      rw [eq]
      exact hn v hv
    · have hwv := mem_singleton.mp hw
      subst w
      have eq : ({u,v} : Speeds).erase v = {u} := by ext t; simp only [mem_erase, mem_insert, mem_singleton]; grind
      rw [eq]
      exact hn u hu
  obtain ⟨a, c, ha, hb, hc, hrel⟩ := full_relation (hs v hv he) hmin
  have hv' : v ∈ ({u,v} : Speeds) := mem_insert.mpr (Or.inr (mem_singleton_self v))
  have hne := ha v hv'
  have heq : a v * (v:ℤ) = dot c b + (-a u) * (u:ℤ) := by
    rw [sum_insert (notMem_singleton.mpr (Ne.symm he)), sum_singleton] at hrel
    linarith
  have hsign : ∃ s : ℤ, s.natAbs = 1 ∧ ((a v).natAbs : ℤ) = s * a v := by
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · exact ⟨-1, by decide, by simp [abs_of_neg hneg]⟩
    · exact ⟨1, by decide, by simp [abs_of_pos hpos]⟩
  obtain ⟨s, hs₁, hs₂⟩ := hsign
  refine ⟨(a v).natAbs, fun i => s * c i, fun _ => s * (-a u), Int.natAbs_pos.mpr hne,
    (hb v hv').trans (relation_le_update hx), ?_, ?_, ?_⟩
  · apply Work2.size_le.mpr
    intro i
    simpa [Int.natAbs_mul, hs₁] using (Work2.size_le.mp hc i).trans (relation_le_update hx)
  · apply Work2.size_le.mpr
    intro i
    simpa [Int.natAbs_mul, hs₁] using (hb u (mem_insert_self u {v})).trans (relation_le_update hx)
  · simp only [hs₂, dot_scale]
    have hg : dot (fun _ => -a u) g = (-a u) * (u:ℤ) := by simp [dot, g]
    rw [hg]
    linear_combination s * heq

private def indices {α : Type*} [DecidableEq α] {A : Finset α} (S : Finset α) : Finset (Fin A.card) :=
  univ.filter fun j => (A.equivFin.symm j).val ∈ S

private def enumeration {α : Type*} (A : Finset α) : Fin A.card ↪ α :=
  A.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)

private lemma map_indices {α : Type*} [DecidableEq α] {A S : Finset α} (hS : S ⊆ A) :
    (indices S : Finset (Fin A.card)).map (enumeration A) = S := by
  ext v
  constructor
  · intro hv
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hv
    exact (mem_filter.mp hj).2
  · intro hv
    refine mem_map.mpr ⟨A.equivFin ⟨v, hS hv⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩
    · simpa [indices] using hv
    · simp [enumeration]

private lemma card_indices {α : Type*} [DecidableEq α] {A S : Finset α} (hS : S ⊆ A) :
    (indices S : Finset (Fin A.card)).card = S.card := by
  calc
    _ = ((indices S : Finset (Fin A.card)).map (enumeration A)).card := (card_map _).symm
    _ = _ := congrArg card (map_indices hS)

private lemma sum_enum {α : Type*} (A : Finset α) {W : Type*} [AddCommMonoid W] (f : α → W) :
    (∑ i : Fin A.card, f (enumeration A i)) = ∑ u ∈ A, f u := by
  classical
  have h : (indices A : Finset (Fin A.card)) = univ := by simp [indices]
  calc
    _ = ∑ u ∈ (indices A).map (enumeration A), f u := by rw [sum_map, h]
    _ = _ := congrArg (fun S => ∑ u ∈ S, f u) (map_indices (Subset.rfl : A ⊆ A))

private lemma adjoin_triples {A : Speeds} {G : Finset Speeds}
    (hB : Represents B b x) (hA : A.card ≤ n) (hm : 0 < A.card)
    (hg : 0 < γ) (hg' : γ ≤ 1) (hx : 2^32 ≤ x) (hlog : (2*n)^32 ≤ 2^x) (hscale : 12 ≤ γ*x)
    (hG : ∀ T ∈ G, T ⊆ A ∧ T.card = 3 ∧ Exceptional b x T ∧
      ∀ e ⊆ T, e.card = 2 → ¬ Exceptional b x e)
    (hdeg : ∀ v ∈ A, γ * n / 12 ≤ ((G.filter fun T => v ∈ T).card : ℝ))
    (hpair : pairDisjoint G) :
    ∃ k ≤ ⌈72/γ⌉₊, ∃ g : Vec k, Represents (B ∪ A) (Fin.append b g) (x^128) := by
  let T := enumeration G
  let v := enumeration A
  have hTG (i : Fin G.card) : T i ∈ G := (G.equivFin.symm i).property
  have hvA (j : Fin A.card) : v j ∈ A := (A.equivFin.symm j).property
  have rows (i : Fin G.card) := hG (T i) (hTG i)
  have rel (i : Fin G.card) := full_relation (rows i).2.2.1 (by
    intro u hu
    apply (rows i).2.2.2 _ (erase_subset _ _)
    rw [card_erase_of_mem hu, (rows i).2.1])
  choose h c hne hh hc he using rel
  let E : Matrix (Fin G.card) (Fin A.card) ℤ := fun i j => if v j ∈ T i then h i (v j) else 0
  let C : Matrix (Fin G.card) (Fin d) ℤ := c
  have hmem (i : Fin G.card) (j : Fin A.card) : E i j ≠ 0 ↔ v j ∈ T i := by
    by_cases hj : v j ∈ T i <;> simp [E, hj, hne i _]
  have D : Design n γ E := by
    constructor
    · intro i
      have hf : (univ.filter fun j => E i j ≠ 0) = indices (T i) := by
        ext j
        simp only [indices, mem_filter, mem_univ, true_and]
        exact hmem i j
      rw [hf, card_indices (rows i).1, (rows i).2.1]
    · intro j
      have hf : (univ.filter fun i => E i j ≠ 0) = indices (G.filter fun S => v j ∈ S) := by
        ext i
        simp only [indices, mem_filter, mem_univ, true_and]
        exact (hmem i j).trans (and_iff_right (hTG i)).symm
      rw [hf, card_indices (filter_subset _ _)]
      exact hdeg _ (hvA j)
    · intro j l hjl
      apply card_le_one_iff.mpr
      intro i i' hi hi'
      apply T.injective
      by_contra hn
      have hp (r : Fin G.card) (hr : r ∈ univ.filter (fun i => E i j ≠ 0 ∧ E i l ≠ 0)) :
          ({v j, v l} : Speeds) ∈ (T r).powersetCard 2 := by
        have ⟨hj, hl⟩ := (mem_filter.mp hr).2
        have hd : v j ≠ v l := fun he => hjl (v.injective he)
        exact mem_powersetCard.mpr ⟨insert_subset ((hmem r j).mp hj)
          (singleton_subset_iff.mpr ((hmem r l).mp hl)), by simp [hd]⟩
      exact disjoint_left.mp (hpair (hTG i) (hTG i') hn) (hp i hi) (hp i' hi')
  let bNat : Fin d → ℕ := fun i => (b i).toNat
  have hb (i : Fin d) : (bNat i : ℤ) = b i := by
    obtain ⟨u, _, hu⟩ := hB.1 i
    simp [bNat, hu]
  have hE (i : Fin G.card) (j : Fin A.card) : (E i j).natAbs ≤ 2^(x^114) := by
    by_cases hj : v j ∈ T i <;> simp [E, hj, hh i _]
  have hC (i : Fin G.card) (j : Fin d) : (C i j).natAbs ≤ 2^(x^114) := Work2.size_le.mp (hc i) j
  have hsol (i : Fin G.card) : (∑ j, E i j * (v j : ℤ)) = ∑ l, C i l * (bNat l : ℤ) := by
    simp only [hb]
    change (∑ j, (if v j ∈ T i then h i (v j) else 0) * (v j : ℤ)) = dot (c i) b
    rw [← he i]
    simp only [ite_mul, zero_mul, ← sum_filter]
    calc
      _ = ∑ u ∈ (indices (T i)).map v, h i u * (u : ℤ) := by rw [sum_map]; rfl
      _ = _ := congrArg (fun S => ∑ u ∈ S, h i u * (u : ℤ)) (map_indices (rows i).1)
  obtain ⟨I, hI, hR⟩ := Height.Work3.result.2 E C v bNat hg hg' hm hA hx hlog hscale D hE hC hsol
  let g : Vec I.card := fun l => (v (enumeration I l) : ℤ)
  refine ⟨I.card, hI, g, adjoin hB update_mono g (fun l => ⟨_, hvA _, rfl⟩) ?_⟩
  intro u hu
  let j := A.equivFin ⟨u, hu⟩
  have hj : v j = u := by simp [v, enumeration, j]
  obtain ⟨q, a, p, hq, hq', ha, hp, h⟩ := hR j
  refine ⟨q, a, fun l => p (enumeration I l), hq, hq', Work2.size_le.mpr ha,
    Work2.size_le.mpr (fun l => hp _), ?_⟩
  simp only [hj, hb] at h
  rw [h]
  congr 1
  exact (sum_enum I (fun l => p l * (v l : ℤ))).symm

/-- Recover a new block from the pair or triple alternative. -/
lemma adjoin_rich (hB : Represents B b x) (hU : U.card ≤ n)
    (hn : 0 < n) (hg : 0 < γ) (hg' : γ ≤ 1/2)
    (hx : 2^32 ≤ x) (hlog : (2*n)^32 ≤ 2^x) (hscale : 12 ≤ γ*x)
    (hs : ∀ v ∈ U, ¬ Exceptional b x {v}) (hR : Rich b x n U γ) :
    ∃ A ⊆ U, ∃ k ≤ ⌈72/γ⌉₊, ∃ b' : Vec (d+k),
      γ * n ≤ A.card ∧ Represents (B ∪ A) b' (x^128) := by
  rcases rich_system hR hU hn hg hg' with ⟨u, _, A, hAU, hu, hsize, hstar⟩ |
    ⟨A, hAU, G, hsize, hG, hdeg, hpair⟩
  · have hk : 1 ≤ ⌈72/γ⌉₊ := Nat.succ_le_of_lt (Nat.ceil_pos.mpr (by positivity))
    exact ⟨A, hAU, 1, hk, _, hsize, adjoin_star (by omega) hB hu hstar (fun v hv => hs v (hAU hv))⟩
  · have hm : 0 < A.card := by
      exact_mod_cast (mul_pos hg (show 0 < (n:ℝ) by exact_mod_cast hn)).trans_le hsize
    obtain ⟨k, hk, g, hr⟩ := adjoin_triples hB ((card_le_card hAU).trans hU) hm
      hg (hg'.trans (by norm_num)) hx hlog hscale hG hdeg hpair
    exact ⟨A, hAU, k, hk, Fin.append b g, hsize, hr⟩

end
end Height.Work7
