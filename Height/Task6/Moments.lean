module

public import Height.Task6.Cubic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! Conversion of the one-, two-, and three-point estimates to the bound (5.6). -/
@[expose] public section
noncomputable section
namespace Height.Work6

open Finset
open scoped Classical

def moment (U : Speeds) (p : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ I ∈ U.powersetCard k, ∏ v ∈ I, p v

theorem moment_one (U : Speeds) (p : ℕ → ℝ) :
    moment U p 1 = ∑ v ∈ U, p v := by
  simp [moment, powersetCard_one, sum_map]

theorem moment_insert {U : Speeds} {v : ℕ} (hv : v ∉ U) (p : ℕ → ℝ) (k : ℕ) :
    moment (insert v U) p (k+1) = moment U p (k+1) + p v * moment U p k := by
  unfold moment
  rw [powersetCard_succ_insert hv, sum_union, sum_image]
  · rw [mul_sum]
    congr 1
    apply sum_congr rfl
    intro I hi
    rw [prod_insert (fun hvI => hv ((mem_powersetCard.mp hi).1 hvI))]
  · intro I hi J hj h
    have hvI : v ∉ I := fun hI => hv ((mem_powersetCard.mp hi).1 hI)
    have hvJ : v ∉ J := fun hJ => hv ((mem_powersetCard.mp hj).1 hJ)
    simpa [hvI, hvJ] using congrArg (erase · v) h
  · refine disjoint_left.mpr fun I hi hj => ?_
    obtain ⟨J, _, rfl⟩ := mem_image.mp hj
    exact hv ((mem_powersetCard.mp hi).1 (mem_insert_self _ _))

theorem moment_two (U : Speeds) (p : ℕ → ℝ) :
    2 * moment U p 2 = (∑ v ∈ U, p v)^2 - ∑ v ∈ U, (p v)^2 := by
  induction U using Finset.induction_on with
  | empty => simp [moment, powersetCard_eq_empty.mpr (by decide : (∅ : Speeds).card < 2)]
  | @insert v U hv ih =>
    rw [moment_insert hv p 1, moment_one, sum_insert hv, sum_insert hv]
    linear_combination ih

theorem moment_nonneg (U : Speeds) (p : ℕ → ℝ)
    (hp : ∀ v ∈ U, 0 ≤ p v) (k : ℕ) : 0 ≤ moment U p k :=
  sum_nonneg fun _ hi => prod_nonneg fun _ hv => hp _ ((mem_powersetCard.mp hi).1 hv)

theorem moment_three (U : Speeds) (p : ℕ → ℝ) (hp : ∀ v ∈ U, 0 ≤ p v) :
    6 * moment U p 3 ≤ (∑ v ∈ U, p v)^3 := by
  induction U using Finset.induction_on with
  | empty => simp [moment, powersetCard_eq_empty.mpr (by decide : (∅ : Speeds).card < 3)]
  | @insert v U hv ih =>
    have hvp := hp v (mem_insert_self _ _)
    have hU : ∀ j ∈ U, 0 ≤ p j := fun j hj => hp j (mem_insert_of_mem hj)
    have hs : 0 ≤ ∑ j ∈ U, p j := sum_nonneg hU
    have h2 := moment_two U p
    have hsq : 0 ≤ ∑ j ∈ U, (p j)^2 := sum_nonneg fun _ _ => sq_nonneg _
    rw [moment_insert hv p 2, sum_insert hv]
    nlinarith only [ih hU, congrArg (fun y : ℝ => 3 * p v * y) h2,
      mul_nonneg hvp hsq, mul_nonneg (sq_nonneg (p v)) hs, pow_nonneg hvp 3]

theorem card_powerset_two_bound (U : Speeds) :
    2 * ((U.powersetCard 2).card : ℝ) ≤ (U.card : ℝ)^2 := by
  rw [card_powersetCard, choose_two_real]
  nlinarith only [Nat.cast_nonneg (α := ℝ) U.card]

theorem card_powerset_three_bound (U : Speeds) :
    6 * ((U.powersetCard 3).card : ℝ) ≤ (U.card : ℝ)^3 := by
  simpa [moment] using moment_three U (fun _ => 1) (by intros; norm_num)

private theorem sum_comparison_error {F : Finset Speeds} {w β b₀ : ℝ}
    (p : ℕ → ℝ) (actual : Speeds → ℝ) (k : ℕ)
    (h : ∀ I ∈ F, |actual I - b₀ * ∏ v ∈ I, p v| ≤ β*w^k) :
    |(∑ I ∈ F, actual I) - b₀ * ∑ I ∈ F, ∏ v ∈ I, p v| ≤ F.card*(β*w^k) := by
  rw [mul_sum, ← sum_sub_distrib]
  calc
    _ ≤ ∑ I ∈ F, |actual I - b₀ * ∏ v ∈ I, p v| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _I ∈ F, β*w^k := sum_le_sum h
    _ = _ := by simp

/-- The weighted estimate uses a joint-mass function, a retained marginal
function and one bound per marked pair. All family indices are unordered. -/
theorem expected_cubic_upper {n d x : ℕ} {b : Vec d} (U : Speeds)
    (P : Finset Speeds) (p : ℕ → ℝ) (joint : Speeds → ℝ) (b₀ β γ : ℝ)
    (hnpos : 1 ≤ n) (hn : U.card ≤ n) (hb : b₀ ∈ Set.Icc (0:ℝ) 1) (hβ : 0 ≤ β)
    (hγ : (P.card : ℝ) ≤ γ * n^2) (hp : ∀ v ∈ U, p v ∈ Set.Icc 0 (2/(n+1:ℝ)))
    (hjoint : ∀ I, 0 ≤ joint I) (hpair : ∀ I ∈ P, joint I ≤ 2*(2/(n+1:ℝ))^2)
    (hmark : ∀ I ∈ U.powersetCard 2, Model.Exceptional b x I → I ∈ P)
    (htransfer : ∀ I ⊆ U, 1 ≤ I.card → I.card ≤ 3 → ¬ Model.Exceptional b x I →
      |joint I - b₀ * ∏ v ∈ I, p v| ≤ β*(2/(n+1:ℝ))^I.card)
    (hsingle : ∀ v ∈ U, ¬ Model.Exceptional b x {v}) :
    let s := ∑ v ∈ U, p v
    18 * (∑ I ∈ (U.powersetCard 3).filter (fun I => ¬ Model.Exceptional b x I), joint I) -
      38 * (∑ I ∈ U.powersetCard 2, joint I) +
      52 * (∑ v ∈ U, joint {v}) - 52*b₀ + 114 * (∑ I ∈ P, joint I) ≤
      b₀*(3*s^3-19*s^2+52*s-52+76/(n+1:ℝ)) + 1064*γ + 204*β := by
  let w : ℝ := 2/(n+1:ℝ)
  let s := ∑ v ∈ U, p v
  let good (k : ℕ) := (U.powersetCard k).filter (fun I => ¬ Model.Exceptional b x I)
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hn' : (U.card : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  have hnw : (n : ℝ)*w ≤ 2 := by
    dsimp [w]
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith
  have hnw0 : 0 ≤ (n : ℝ)*w := mul_nonneg hn0 hw
  have hγw : (P.card : ℝ)*w^2 ≤ 4*γ := by
    have hpn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hγ0 : 0 ≤ γ := nonneg_of_mul_nonneg_left
      ((Nat.cast_nonneg P.card).trans hγ)
      (pow_pos hpn 2)
    calc
      _ ≤ (γ * n^2) * w^2 := by gcongr
      _ = γ * ((n:ℝ)*w)^2 := by ring
      _ ≤ γ * 2^2 := by gcongr
      _ = _ := by ring
  have hgood (k : ℕ) (hk : 1 ≤ k) (hk' : k ≤ 3) :
      |(∑ I ∈ good k, joint I) - b₀ * ∑ I ∈ good k, ∏ v ∈ I, p v| ≤
        (good k).card * (β*w^k) := by
    apply sum_comparison_error
    intro I hi
    obtain ⟨hs, hc⟩ := mem_powersetCard.mp (mem_filter.mp hi).1
    simpa [hc] using htransfer I hs (by omega) (by omega) (mem_filter.mp hi).2
  have hq (k : ℕ) (hk : k = 2 ∨ k = 3) :
      (good k).card * (β*w^k) ≤ if k = 2 then 2*β else (4/3)*β := by
    have hcg : ((good k).card : ℝ) ≤ (U.powersetCard k).card := by
      exact_mod_cast card_filter_le _ _
    rcases hk with rfl | rfl
    · change _ ≤ 2*β
      have h : 2*((good 2).card : ℝ) ≤ (n:ℝ)^2 :=
        (mul_le_mul_of_nonneg_left hcg (by norm_num)).trans
          ((card_powerset_two_bound U).trans (by gcongr))
      calc
        _ ≤ ((n:ℝ)^2 / 2) * (β*w^2) := by gcongr; linarith
        _ = β*((n:ℝ)*w)^2 / 2 := by ring
        _ ≤ β*2^2/2 := by gcongr
        _ = _ := by ring
    · change _ ≤ (4/3)*β
      have h : 6*((good 3).card : ℝ) ≤ (n:ℝ)^3 :=
        (mul_le_mul_of_nonneg_left hcg (by norm_num)).trans
          ((card_powerset_three_bound U).trans (by gcongr))
      calc
        _ ≤ ((n:ℝ)^3 / 6) * (β*w^3) := by gcongr; linarith
        _ = β*((n:ℝ)*w)^3 / 6 := by ring
        _ ≤ β*2^3/6 := by gcongr
        _ = _ := by ring
  have htriple : 18 * (∑ I ∈ good 3, joint I) ≤ b₀*(3*s^3) + 24*β := by
    have h := (abs_le.mp ((hgood 3 (by decide) (by decide)).trans
      (by simpa using hq 3 (.inr rfl)))).2
    have hsub : (∑ I ∈ good 3, ∏ v ∈ I, p v) ≤ moment U p 3 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun I hI _ =>
        prod_nonneg fun v hv => (hp v ((mem_powersetCard.mp hI).1 hv)).1
    nlinarith only [h, mul_le_mul_of_nonneg_left hsub hb.1,
      mul_le_mul_of_nonneg_left (moment_three U p (fun v hv => (hp v hv).1)) hb.1]
  have hbad :
      (∑ I ∈ (U.powersetCard 2).filter (Model.Exceptional b x), ∏ v ∈ I, p v) ≤ 4*γ := by
    calc
      _ ≤ ∑ _I ∈ (U.powersetCard 2).filter (Model.Exceptional b x), w^2 := by
        apply sum_le_sum
        intro I hi
        obtain ⟨hIU, hIc⟩ := mem_powersetCard.mp (mem_filter.mp hi).1
        rw [← hIc, ← prod_const]
        exact Finset.prod_le_prod₀ (fun v hv => (hp v (hIU hv)).1) (fun v hv => (hp v (hIU hv)).2)
      _ ≤ (P.card : ℝ)*w^2 := by
        simp only [sum_const, nsmul_eq_mul]
        apply mul_le_mul_of_nonneg_right _ (sq_nonneg w)
        exact_mod_cast card_le_card (fun I hi => hmark I (mem_filter.mp hi).1 (mem_filter.mp hi).2)
      _ ≤ _ := hγw
  have hsq : ∑ v ∈ U, (p v)^2 ≤ 4/(n+1:ℝ) := by
    calc
      _ ≤ ∑ _v ∈ U, w^2 := sum_le_sum fun v hv => pow_le_pow_left₀ (hp v hv).1 (hp v hv).2 2
      _ = (U.card : ℝ)*w^2 := by simp
      _ ≤ (n:ℝ)*w^2 := by gcongr
      _ = ((n:ℝ)*w)*w := by ring
      _ ≤ 2*w := by gcongr
      _ = _ := by dsimp [w]; ring
  have hpair' : -38 * (∑ I ∈ U.powersetCard 2, joint I) ≤
      b₀*(-19*s^2+76/(n+1:ℝ)) + 152*γ + 76*β := by
    have h := (abs_le.mp ((hgood 2 (by decide) (by decide)).trans
      (by simpa using hq 2 (.inl rfl)))).1
    have hsub : ∑ I ∈ good 2, joint I ≤ ∑ I ∈ U.powersetCard 2, joint I :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun I _ _ => hjoint I
    have he : (∑ I ∈ good 2, ∏ v ∈ I, p v) +
        (∑ I ∈ (U.powersetCard 2).filter (Model.Exceptional b x), ∏ v ∈ I, p v) =
          moment U p 2 := by
      rw [add_comm, sum_filter_add_sum_filter_not]
      rfl
    have hg₀ : 0 ≤ 4*γ := hγw.trans' (by positivity)
    have hbp : b₀*(4*γ) ≤ 4*γ := by nlinarith only [mul_nonneg (sub_nonneg.mpr hb.2) hg₀]
    have hcalc : b₀ * (4/(n+1:ℝ)) * 19 = b₀ * (76/(n+1:ℝ)) := by ring
    nlinarith only [h, hsub, hbp, hcalc, mul_le_mul_of_nonneg_left hbad hb.1,
      mul_le_mul_of_nonneg_left hsq hb.1, congrArg (b₀ * ·) he,
      congrArg (b₀ * ·) (moment_two U p)]
  have hsing : 52 * (∑ v ∈ U, joint {v}) ≤ b₀*(52*s)+104*β := by
    have hterm (v : ℕ) (hv : v ∈ U) : joint {v} ≤ b₀*p v+β*w := by
      have h := htransfer {v} (singleton_subset_iff.mpr hv) (by simp) (by simp) (hsingle v hv)
      have := (abs_le.mp h).2
      simp [w] at this ⊢
      linarith
    have hs := sum_le_sum hterm
    rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hs
    have hh : (U.card : ℝ)*(β*w) ≤ 2*β := by
      calc
        _ ≤ (n:ℝ)*(β*w) := by gcongr
        _ = β*((n:ℝ)*w) := by ring
        _ ≤ β*2 := by gcongr
        _ = _ := by ring
    nlinarith only [hs, hh]
  have hmarked : 114 * (∑ I ∈ P, joint I) ≤ 912 * γ := by
    have h := sum_le_sum hpair
    simp only [sum_const, nsmul_eq_mul] at h
    linarith only [h, hγw]
  dsimp only
  change _ + 114 * (∑ I ∈ P, joint I) ≤
    b₀*(3*s^3-19*s^2+52*s-52+76/(n+1:ℝ)) + 1064*γ + 204*β
  linarith only [htriple, hpair', hsing, hmarked]

end Height.Work6
