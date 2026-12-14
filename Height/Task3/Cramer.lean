module

public import Height.Task3.Minor
public import Height.Task3.Reduction

/-! Simultaneous Cramer expressions on a full minor of the reduced system. -/
public section
namespace Height.Work3
open Matrix Finset

variable {I J L : Type} [Fintype I] [Fintype J] [DecidableEq J] {R : ℕ}

theorem determinantBound (M : Matrix J J ℤ) (h : ∀ i j, (M i j).natAbs ≤ R) :
    M.det.natAbs ≤ (Fintype.card J).factorial * R ^ Fintype.card J := by
  rw [Matrix.det_apply', ← Fintype.card_perm, ← card_univ]
  refine sum_bound fun σ _ => ?_
  rw [Int.cast_id, Int.natAbs_mul, Int.units_natAbs, one_mul, Int.natAbs_prod]
  simpa using prod_le_pow_card univ (fun i => (M (σ i) i).natAbs) R (fun i _ => h _ _)

private lemma replacementBound (M : Matrix J J ℤ) (h : ∀ i j, (M i j).natAbs ≤ R)
    (w : J → ℤ) (hw : ∀ i, (w i).natAbs ≤ R) (j : J) :
    (M.cramer w j).natAbs ≤ (Fintype.card J).factorial * R ^ Fintype.card J := by
  rw [cramer_apply]
  apply determinantBound
  intro i k
  rw [updateCol_apply]
  split
  · exact hw i
  · exact h i k

private lemma cramerSum (M : Matrix J J ℤ) (s : Finset L) (Z : J → L → ℤ) (b : L → ℤ)
    (j : J) :
    M.cramer (fun i => ∑ l ∈ s, Z i l * b l) j =
      ∑ l ∈ s, M.cramer (fun i => Z i l) j * b l := by
  rw [← sum_cramer_apply]
  refine sum_congr rfl fun l _ => ?_
  have h : (fun i => Z i l * b l) = b l • (fun i => Z i l) := by
    ext i
    exact mul_comm _ _
  rw [h, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

private lemma cramerEq (M : Matrix J J ℤ) (u : J → ℤ) (j : J) :
    M.det * u j = M.cramer (M *ᵥ u) j := by
  rw [cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec,
    one_mulVec, Pi.smul_apply, smul_eq_mul]

/-- The complement of the pivot columns consists of actual temporary vertices.
The same signed denominator works for every pivot and every free vertex. -/
theorem eliminate [Fintype L] {K : ℕ} (E : Matrix I J ℤ) (F : Matrix I L ℤ)
    (u : J → ℤ) (b : L → ℤ) (hs : E *ᵥ u = F *ᵥ b)
    (he : ∀ i j, (E i j).natAbs ≤ R) (hf : ∀ i j, (F i j).natAbs ≤ R)
    (hr : Fintype.card J ≤ (rat E).rank + K) :
    ∃ U : Finset J, U.card ≤ K ∧ ∃ D : ℤ, D ≠ 0 ∧
      D.natAbs ≤ (rat E).rank.factorial * R ^ (rat E).rank ∧
      ∀ j, ∃ (a : L → ℤ) (c : J → ℤ),
        (∀ l, (a l).natAbs ≤ (rat E).rank.factorial * R ^ (rat E).rank) ∧
        (∀ k, (c k).natAbs ≤ (rat E).rank.factorial * R ^ (rat E).rank) ∧
        D * u j = (∑ l, a l * b l) + ∑ k ∈ U, c k * u k := by
  obtain ⟨P, g, hc, hd⟩ := fullMinor (rat E)
  let M := E.submatrix g (Subtype.val : P → J)
  let U := univ \ P
  have hn : M.det ≠ 0 := by
    intro h
    apply hd
    have hmap := (Int.castRingHom ℚ).map_det M
    rw [h, map_zero] at hmap
    exact hmap.symm
  have hm (i j) : (M i j).natAbs ≤ R := he _ _
  have hb := determinantBound M hm
  rw [Fintype.card_coe, hc] at hb
  have hu : U.card ≤ K := by
    rw [show U = univ \ P from rfl, card_sdiff_of_subset (subset_univ P), card_univ, hc]
    omega
  let v : P → ℤ := fun i => u i.val
  have hmv : M *ᵥ v = (fun i => ∑ l, F (g i) l * b l) -
      (fun i => ∑ k ∈ U, E (g i) k * u k) := by
    funext i
    rw [Pi.sub_apply, eq_sub_iff_add_eq, add_comm]
    have hi : (∑ k, E (g i) k * u k) = ∑ l, F (g i) l * b l := congrFun hs (g i)
    rw [← hi]
    have hx := sum_sdiff (f := fun k => E (g i) k * u k) (subset_univ P)
    rw [sum_subtype P (p := fun k => k ∈ P) (fun k => Iff.rfl)] at hx
    exact hx
  refine ⟨U, hu, M.det, hn, hb, fun j => ?_⟩
  by_cases hj : j ∈ P
  · let i : P := ⟨j, hj⟩
    refine ⟨fun l => M.cramer (fun s => F (g s) l) i,
      fun k => -M.cramer (fun s => E (g s) k) i, ?_, ?_, ?_⟩
    · intro l
      simpa only [Fintype.card_coe, hc] using
        replacementBound M hm (fun s => F (g s) l) (fun s => hf _ _) i
    · intro k
      simpa only [Int.natAbs_neg, Fintype.card_coe, hc] using
        replacementBound M hm (fun s => E (g s) k) (fun s => he _ _) i
    · change M.det * v i = _
      rw [cramerEq M v i, hmv, map_sub, Pi.sub_apply, cramerSum M univ (fun s => F (g s)) b,
        cramerSum M U (fun s => E (g s)) u]
      simp only [neg_mul, sum_neg_distrib, sub_eq_add_neg]
  · have hju : j ∈ U := mem_sdiff.mpr ⟨mem_univ _, hj⟩
    refine ⟨fun _ => 0, fun k => if k = j then M.det else 0, by simp, ?_, ?_⟩
    · intro k
      by_cases e : k = j <;> simp [e, hb]
    · simp [ite_mul, hju]

end Height.Work3
