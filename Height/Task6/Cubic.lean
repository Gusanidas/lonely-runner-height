module

public import Height.Round2
public import Mathlib.Data.Nat.Choose.Cast

/-! Unordered incidence counts and the pointwise cubic estimate from §5. -/
@[expose] public section
namespace Height.Work6

open Finset
open scoped Classical

/-- The pair cover is inherited by the sets active at any given time. -/
theorem triple_count {d x : ℕ} {b : Vec d} {U S : Speeds} (hS : S ⊆ U)
    {P : Finset Speeds}
    (hcover : ∀ I ⊆ U, 2 ≤ I.card → I.card ≤ 3 →
      Model.Exceptional b x I → ∃ e ∈ P, e ⊆ I)
    (hp : ∀ e ∈ P, e.card = 2) :
    S.card.choose 3 ≤ ((S.powersetCard 3).filter
      fun I => ¬ Model.Exceptional b x I).card +
      (S.card - 2) * (P.filter fun e => e ⊆ S).card := by
  let triples := S.powersetCard 3
  let bad := triples.filter (Model.Exceptional b x)
  let marked := P.filter fun e => e ⊆ S
  let extensions (e : Speeds) := triples.filter (e ⊆ ·)
  have hbad : bad ⊆ marked.biUnion extensions := by
    intro I hI
    obtain ⟨hi, hex⟩ := mem_filter.mp hI
    obtain ⟨his, hic⟩ := mem_powersetCard.mp hi
    obtain ⟨e, hep, hei⟩ := hcover I (his.trans hS) (by omega) (by omega) hex
    exact mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨hep, hei.trans his⟩,
      mem_filter.mpr ⟨hi, hei⟩⟩
  have hcount (e : Speeds) (he : e ∈ marked) : (extensions e).card ≤ S.card - 2 := by
    obtain ⟨hep, hes⟩ := mem_filter.mp he
    have hc := hp e hep
    dsimp [extensions, triples]
    rw [card_filter_powersetCard_subset e S 3 hes (by omega), hc]
    simp
  have hle : bad.card ≤ (S.card - 2) * marked.card := calc
    _ ≤ (marked.biUnion extensions).card := card_le_card hbad
    _ ≤ ∑ e ∈ marked, (extensions e).card := card_biUnion_le
    _ ≤ ∑ _e ∈ marked, (S.card - 2) := sum_le_sum hcount
    _ = _ := by simp [Nat.mul_comm]
  have hsplit := card_filter_add_card_filter_not (s := triples) (Model.Exceptional b x)
  rw [card_powersetCard] at hsplit
  change bad.card + ((S.powersetCard 3).filter
    fun I => ¬ Model.Exceptional b x I).card = S.card.choose 3 at hsplit
  change S.card.choose 3 ≤ _ + (S.card - 2) * marked.card
  omega

theorem choose_two_real (k : ℕ) :
    2 * (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
  rw [Nat.cast_choose_two]
  ring

theorem choose_three_real (k : ℕ) :
    6 * (k.choose 3 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) * ((k : ℝ) - 2) := by
  by_cases hk : 2 ≤ k
  · have h := (Nat.descFactorial_eq_factorial_mul_choose k 3).symm
    have hn : 6 * k.choose 3 = (k-2) * ((k-1)*k) := by
      simpa [Nat.descFactorial_succ, show Nat.factorial 3 = 6 by decide] using h
    have hr := congrArg (fun n : ℕ => (n : ℝ)) hn
    push_cast [Nat.cast_sub hk, Nat.cast_sub (show 1 ≤ k by omega)] at hr
    linarith only [hr]
  · interval_cases k <;> norm_num [Nat.choose]

noncomputable def cubic (k g p : ℕ) : ℝ :=
  18*g - 38*(k.choose 2 : ℝ) + 52*k - 52 + 114*p

theorem cubic_lower (k g p : ℕ) (h : k.choose 3 ≤ g + (k-2)*p) :
    (if k = 1 ∨ k = 4 then 0 else 8 : ℝ) - (if k = 0 then 60 else 0) ≤
      cubic k g p := by
  by_cases hk : k ≤ 8
  · interval_cases k <;> norm_num [cubic, Nat.choose] at h ⊢
    all_goals
      try linarith only [Nat.cast_nonneg (α := ℝ) g, Nat.cast_nonneg (α := ℝ) p]
    all_goals
      have hc := (Nat.cast_le (α := ℝ)).mpr h
      push_cast at hc
      linarith only [hc, Nat.cast_nonneg (α := ℝ) g, Nat.cast_nonneg (α := ℝ) p]
  have hk9 : 9 ≤ k := by omega
  have hk' : (9 : ℝ) ≤ k := by exact_mod_cast hk9
  have hc := (Nat.cast_le (α := ℝ)).mpr h
  push_cast [Nat.cast_sub (show 2 ≤ k by omega)] at hc
  have hg : 0 ≤ (g : ℝ) := Nat.cast_nonneg g
  have hcoef : 0 ≤ (18 : ℝ)*((k:ℝ)-2)-114 := by linarith
  have he : 0 ≤ (18*((k:ℝ)-2)-114)*(g:ℝ) := mul_nonneg hcoef hg
  have hm : 0 ≤ (k:ℝ)-9 := by linarith
  have hs : 0 ≤ (k:ℝ)-2 := by linarith
  have fid : ((k:ℝ)-2) * (52*(k:ℝ)-60) ≥ 0 :=
    mul_nonneg hs (by linarith)
  have hbound : 0 ≤ ((k:ℝ)-2)*(cubic k g p - 8) := by
    unfold cubic
    nlinarith only [he, fid, choose_two_real k, choose_three_real k,
      mul_nonneg (sub_nonneg.mpr hc) (by norm_num : (0 : ℝ) ≤ 114),
      congrArg (fun y : ℝ => ((k:ℝ)-2)*y) (choose_two_real k),
      congrArg (fun y : ℝ => ((k:ℝ)-2)*y) (choose_three_real k)]
  have hout : 0 ≤ cubic k g p - 8 :=
    nonneg_of_mul_nonneg_right hbound (by linarith)
  simp [show k ≠ 1 by omega, show k ≠ 4 by omega, show k ≠ 0 by omega]
  linarith

end Height.Work6
