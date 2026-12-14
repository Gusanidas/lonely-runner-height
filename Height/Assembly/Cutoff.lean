module

public import Height.Assembly.Descent
public import Mathlib.Analysis.SpecialFunctions.Pow.NthRootLemmas

@[expose] public section

/-! The effective dyadic cutoff in Corollary 1.2. Only integer powers,
Newton roots, a binary ceiling and a rational ceiling are used for computation. -/
namespace Height
namespace Checking
open Real Finset

def cubeUp (a : ℕ) : ℕ := if a = 0 then 0 else Nat.nthRoot 3 (a-1) + 1

theorem cubeUp_le {a b : ℕ} : cubeUp a ≤ b ↔ a ≤ b^3 := by
  unfold cubeUp
  split
  · subst a
    simp
  · rw [Nat.succ_le_iff, Nat.nthRoot_lt_iff (by decide : 3 ≠ 0)]
    omega

lemma cubeUp_spec (j k : ℕ) :
    cubeUp (j^k) = ⌈(j:ℝ) ^ ((k:ℝ) / 3)⌉₊ := by
  apply eq_of_forall_ge_iff
  intro b
  rw [cubeUp_le, Nat.ceil_le, ← pow_le_pow_iff_left₀
    (by positivity : 0 ≤ (j:ℝ) ^ ((k:ℝ) / 3)) (Nat.cast_nonneg b) (by decide : 3 ≠ 0),
    ← Real.rpow_mul_natCast (Nat.cast_nonneg j), show (k:ℝ)/3 * ((3:ℕ):ℝ) = k by norm_num,
    Real.rpow_natCast]
  norm_cast

def exponent (C : ℚ) (j : ℕ) : ℕ :=
  2 * ⌈C⌉₊ * cubeUp (j^2) * cubeUp (Nat.clog 2 (2*j) ^ 4)

def dyadic (C : ℚ) (j : ℕ) : ℕ := 2 ^ exponent C j

lemma log_le_clog {a : ℕ} (ha : 0 < a) : log a ≤ (Nat.clog 2 a:ℝ) := by
  have h : (a:ℝ) ≤ (2:ℝ)^Nat.clog 2 a := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) a
  apply (log_le_log (by positivity) h).trans
  rw [log_pow]
  exact mul_le_of_le_one_right (by positivity) (by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)])

lemma dyadic_lower {C : ℚ} (hc : 0 < C) {j : ℕ} (hj : 1 ≤ j) :
    (C:ℝ) * phi j ≤ log (dyadic C j : ℝ) := by
  have hj' : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have hl : log (2*(j:ℝ)) ≤ Nat.clog 2 (2*j) := by
    simpa using log_le_clog (show 0 < 2*j by omega)
  have hv : 0 ≤ log (2*(j:ℝ)) := log_nonneg (by linarith)
  have h₁ : (C:ℝ) ≤ (⌈C⌉₊:ℝ) := by exact_mod_cast Nat.le_ceil C
  have h₂ : (j:ℝ) ^ (2/3:ℝ) ≤ (cubeUp (j^2):ℝ) := by
    rw [cubeUp_spec]
    push_cast
    exact Nat.le_ceil _
  have h₃ : log (2*(j:ℝ)) ^ (4/3:ℝ) ≤ (cubeUp ((Nat.clog 2 (2*j))^4):ℝ) := by
    rw [cubeUp_spec]
    push_cast
    exact (rpow_le_rpow hv hl (by norm_num : (0:ℝ) ≤ 4/3)).trans (Nat.le_ceil _)
  rw [dyadic,Nat.cast_pow,log_pow,exponent,phi]
  push_cast
  calc
    _ ≤ (⌈C⌉₊:ℝ) * ((cubeUp (j^2):ℝ) * (cubeUp (Nat.clog 2 (2*j) ^ 4):ℝ)) :=
      mul_le_mul h₁ (mul_le_mul h₂ h₃ (by positivity) (by positivity))
        (by positivity) (by positivity)
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left Work1.log_half
        (by positivity : 0 ≤ 2 * (⌈C⌉₊:ℝ) * (cubeUp (j^2):ℝ) * (cubeUp (Nat.clog 2 (2*j) ^ 4):ℝ))
      linarith only [h]

/-- The test uses primitive integer speeds. Each tuple is a subset of a finite interval. -/
def Checked (j B : ℕ) : Prop :=
  ∀ V, Valid j V → divisor V = 1 → topSpeed V ≤ B → Safe j V

lemma primitive {j : ℕ} {V : Speeds} (hj : 2 ≤ j) (hv : Valid j V) (bad : ¬ Safe j V) :
    ∃ W, Valid j W ∧ divisor W = 1 ∧ ¬ Safe j W ∧ (topSpeed W:ℝ) = height V := by
  have card := hv.2
  have ne : V.Nonempty := card_pos.mp (by omega)
  let g := divisor V
  let W := V.image fun v => v / g
  have hg : 0 < g := Work1.divisor_pos hv.1 ne
  have eq : Work1.dilate g W = V := Work1.dilate_div (dvd_refl _)
  have cw : W.card = V.card := (Work1.dilate_card hg W).symm.trans (congrArg Finset.card eq)
  have pw : Positive W := by
    intro v h
    have h' : g*v ∈ V := eq ▸ mem_image_of_mem (fun u => g*u) h
    exact Nat.pos_of_mul_pos_left (hv.1 _ h')
  have dw : divisor W = 1 := by
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [← Work1.dilate_gcd,eq,mul_one]
  have fail : ¬ Safe j W := by
    rintro ⟨t,ht⟩
    obtain ⟨x,rfl⟩ := QuotientAddGroup.mk_surjective t
    apply bad
    refine ⟨((x/g:ℝ):UnitAddCircle),?_⟩
    rw [← eq]
    intro v h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    have e : g • ((x/(g:ℝ):ℝ) : UnitAddCircle) = (x:UnitAddCircle) := by
      rw [← AddCircle.coe_nsmul,nsmul_eq_mul,mul_div_cancel₀ _ (by positivity)]
    rw [mul_comm,mul_smul,e]
    exact ht u hu
  have top : topSpeed V = g * topSpeed W := by
    rw [← eq]
    apply le_antisymm
    · apply Finset.sup_le
      intro v h
      obtain ⟨u,hu,rfl⟩ := mem_image.mp h
      exact Nat.mul_le_mul_left _ (le_sup (f := id) hu)
    · obtain ⟨u,hu,he⟩ := W.exists_mem_eq_sup (card_pos.mp (by omega)) id
      rw [topSpeed,he]
      exact le_sup (f := id) (mem_image_of_mem (fun u => g*u) hu)
  refine ⟨W,⟨pw,cw ▸ card⟩,dw,fail,?_⟩
  change (topSpeed W:ℝ) = (topSpeed V:ℝ)/g
  rw [top,Nat.cast_mul,mul_div_cancel_left₀ _ (by positivity)]

theorem step {C : ℚ} {N₀ j : ℕ} (heightBound : HeightGoal C N₀) (hj : N₀ ≤ j)
    (ih : ∀ i, 2 ≤ i → i < j → LR i) (test : Checked j (dyadic C j)) : LR j := by
  intro V hv
  by_contra bad
  have j2 := heightBound.2.1.trans hj
  obtain ⟨W,hw,prim,f,eq⟩ := primitive j2 hv bad
  have l := heightBound.2.2.1 j V hj hv ih (Descent.cover_of_failure bad)
  apply f
  refine test W hw prim ?_
  have hp := Work1.top_positive hw.1 (card_pos.mp (by have := hw.2; omega))
  have h : log (topSpeed W) ≤ log (dyadic C j : ℝ) := by
    rw [eq]
    exact l.trans (dyadic_lower heightBound.1 (by omega))
  have h' : 0 < (dyadic C j:ℝ) := by unfold dyadic; positivity
  exact_mod_cast (log_le_log_iff (by positivity) h').mp h

def Through (N : ℕ) : Prop := ∀ j, 2 ≤ j → j ≤ N → LR j

/-- The new reduction, independent of any external bound for small counts. -/
theorem through {C : ℚ} {N₀ N : ℕ} (hh : HeightGoal C N₀)
    (base : ∀ j, 2 ≤ j → j ≤ N → j < N₀ → LR j)
    (tests : ∀ j, N₀ ≤ j → j ≤ N → Checked j (dyadic C j)) : Through N := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj le
    rcases lt_or_ge j N₀ with h | h
    · exact base j hj le h
    · exact step hh h (fun i hi lt => ih i lt hi (lt.le.trans le)) (tests j h le)

lemma two : LR 2 := by
  intro V hv
  obtain ⟨v,hv'⟩ := card_eq_one.mp (show V.card = 1 by have := hv.2; omega)
  subst V
  have hp := hv.1 v (by simp)
  refine ⟨(((1/2:ℝ)/v:ℝ) : UnitAddCircle),?_⟩
  intro u hu
  obtain rfl := mem_singleton.mp hu
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul,mul_div_cancel₀ _ (by positivity),
    AddCircle.norm_half_period_eq]
  norm_num

def classicalBound (j : ℕ) := Nat.choose j 2 ^ (j-2)

def cutoff (C : ℚ) (N₀ j : ℕ) :=
  if j < N₀ then classicalBound j else min (classicalBound j) (dyadic C j)

/-- The precise small-count and minimum-cutoff input still needed from Theorem A.
Only a bounded counterexample is needed when the smaller cases hold. -/
def ClassicalReduction : Prop :=
  ∀ j, 3 ≤ j → (∀ i, 2 ≤ i → i < j → LR i) → ¬ LR j →
    ∃ V, Valid j V ∧ divisor V = 1 ∧ topSpeed V ≤ classicalBound j ∧ ¬ Safe j V

theorem through_iff {C : ℚ} {N₀ N : ℕ} (hh : HeightGoal C N₀) (old : ClassicalReduction) :
    Through N ↔ ∀ j, 3 ≤ j → j ≤ N → Checked j (cutoff C N₀ j) := by
  constructor
  · exact fun h j hj hN V hv _ _ => h j (by omega) hN V hv
  intro tests j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj le
    by_cases h2 : j = 2
    · exact h2.symm ▸ two
    have h3 : 3 ≤ j := by omega
    have small : ∀ i, 2 ≤ i → i < j → LR i :=
      fun i hi lt => ih i lt hi (lt.le.trans le)
    have test := tests j h3 le
    by_contra bad
    obtain ⟨V,hv,dv,bv,fail⟩ := old j h3 small bad
    apply fail
    apply test V hv dv
    unfold cutoff
    split
    · exact bv
    next h =>
      apply le_min bv
      have bound := hh.2.2.1 j V (le_of_not_gt h) hv small (Descent.cover_of_failure fail)
      rw [height,dv,Nat.cast_one,div_one] at bound
      have p := Work1.top_positive hv.1 (card_pos.mp (by have := hv.2; omega))
      have q : 0 < (dyadic C j:ℝ) := by unfold dyadic; positivity
      exact_mod_cast (log_le_log_iff (by positivity) q).mp
        (bound.trans (dyadic_lower hh.1 (by omega)))

end Checking
end Height
