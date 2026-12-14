module

public import Height.Task1.Escape
public import Height.Task1.Load
public import Height.Task1.Primes

@[expose] public section

namespace Height.Work1
open Finset Real LonelyRunner.FirstFailure.ThreeSpeed
noncomputable section
open scoped Classical

/-- If a divisor has these light loads, then no weak cover is possible.
This is the common application of the smaller-tuple hypothesis. -/
theorem light_impossible {σ Y X m η : ℝ} {N D : ℕ} {V S : Speeds}
    (H : GrowthInput σ N V S) (prim : divisor V = 1) (hg : D ∣ divisor S)
    (hd : 1 < D) (hy : 1 < Y) (hx : 1 < X) (xy : X < Y^7)
    (he : 0 < η) (he' : 14*η ≤ 1/2) (onset : (⌈12/(η/2)⌉₊:ℝ) ≤ Y)
    (large : ∀ p ∈ D.primeFactors, Y ≤ p)
    (hm : 0 ≤ m) (load : ∀ p ∈ D.primeFactors, ((slots V D X p).card:ℝ) ≤ m)
    (small : 4*m/N ≤ η/2)
    (cb : 2/(N:ℝ) + 1/Y^2 ≤ η) (cl : m*(2/N + 1/Y^2) ≤ η/2)
    (long : (missing V S:ℝ)*(2/N + 1/X) < 1-14*η)
    (cost : 24*budgetConstant (η/2)*m^3*log (2*(missing V S:ℝ)) ≤ (moving V D).card/2) :
    False := by
  let _ : NeZero D := ⟨by omega⟩
  have hn : 0 < N := by have := H.valid.2; omega
  have hN : (0:ℝ) < N := by exact_mod_cast hn
  have hY : 0 < Y := by linarith
  have hX : 0 < X := by linarith
  let P := D.primeFactors.filter (fun p : ℕ => (p:ℝ) ≤ X)
  let C := (moving V D).filter fun v => (period D v:ℝ) ≤ X ∧ ¬(period D v).Prime
  let L := (moving V D).filter fun v => X < (period D v:ℝ)
  have mp (p) (hp : p ∈ P) := (mem_filter.mp hp).1
  have top (p) (hp : p ∈ P) : (p:ℝ) ≤ X := (mem_filter.mp hp).2
  have pr (p) (hp : p ∈ P) := Nat.prime_of_mem_primeFactors (mp p hp)
  have dv (p) (hp : p ∈ P) := (Nat.mem_primeFactors.mp (mp p hp)).2.1
  have bot (p) (hp : p ∈ P) := large p (mp p hp)
  have big (p) (hp : p ∈ P) : ⌈12/(η/2)⌉₊ ≤ p := by exact_mod_cast onset.trans (bot p hp)
  have raw (p) (hp : p ∈ P) : row V D p ⊆ slots V D X p := by
    intro v hv
    obtain ⟨hvV,rfl⟩ := mem_row.mp hv
    exact mem_filter.mpr ⟨hvV,dvd_refl _,top _ hp⟩
  have cnt (p) (hp : p ∈ P) : ((row V D p).card:ℝ) ≤ m :=
    (Nat.cast_le.mpr (card_le_card (raw p hp))).trans (load p (mp p hp))
  have sz (p) (hp : p ∈ P) : ((row V D p).card:ℝ) ≤ missing V S := by
    apply Nat.cast_le.mpr
    apply card_le_card
    apply Subset.trans _ (moving_subset hg)
    intro v hv
    obtain ⟨hv,e⟩ := mem_row.mp hv
    exact mem_moving.mpr ⟨hv,fun h => (pr p hp).ne_one (e.symm.trans ((period_one v).mpr h))⟩
  have reci := reciprocal_sum hy hx (xy.le.trans (pow_le_pow_right₀ hy.le (by decide : 7 ≤ 12)))
    pr bot top
  obtain ⟨A,pos,cA,pass⟩ := simultaneous_tests H.valid.1 hN
    (by positivity : 0 < η/2) (by linarith) P big dv hm
    (show 1 ≤ (missing V S:ℝ) by exact_mod_cast H.deficit) cnt sz small reci
  have tc : 2*A.card ≤ (moving V D).card := by
    have h := cA.trans cost
    exact_mod_cast (show 2*(A.card:ℝ) ≤ (moving V D).card by linarith)
  obtain ⟨t,ht,cov⟩ := moving_witness H hg (moving_pos prim hd) pos tc
  have sh (v) (hv : v ∈ C) : (period D v:ℝ) ≤ X := (mem_filter.mp hv).2.1
  have ch (v) (hv : v ∈ C) : 2/(N:ℝ) + 1/(period D v:ℝ) ≤ 2/N + 1/Y^2 := by
    obtain ⟨hmv,_,nc⟩ := mem_filter.mp hv
    have h1 : 1 < period D v := by
      have h := mt (period_one v).mp (mem_moving.mp hmv).2
      have h' := period_pos (D := D) v
      omega
    have l := composite_large h1 nc hY.le fun p hp =>
      large p (Nat.primeFactors_mono (period_dvd D v) (NeZero.ne D) hp)
    exact add_le_add_right (one_div_le_one_div_of_le (by positivity) l) _
  have count (p) : ((C.filter fun v => p ∈ (period D v).primeFactors).card:ℝ) ≤ m := by
    rcases (C.filter fun v => p ∈ (period D v).primeFactors).eq_empty_or_nonempty with h|⟨v,hv⟩
    · simpa only [h, card_empty, Nat.cast_zero] using hm
    have hp := Nat.primeFactors_mono (period_dvd D v) (NeZero.ne D) (mem_filter.mp hv).2
    apply le_trans _ (load p hp)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro u hu
    obtain ⟨hu,hpu⟩ := mem_filter.mp hu
    exact mem_filter.mpr ⟨(mem_moving.mp (mem_filter.mp hu).1).1,
      (Nat.mem_primeFactors.mp hpu).2.1, sh u hu⟩
  have lsize : (L.card:ℝ) ≤ missing V S :=
    Nat.cast_le.mpr (card_le_card ((filter_subset _ _).trans (moving_subset hg)))
  obtain ⟨z,zp,zc,zl⟩ := escape_rows P C L hN hY.le hX xy large he.le he' mp
    (pass t ht) sh ch (by positivity) cb
    (fun p => (mul_le_mul_of_nonneg_right (count p) (by positivity)).trans cl)
    (fun _ hv => (mem_filter.mp hv).2)
    (lt_of_le_of_lt (mul_le_mul_of_nonneg_right lsize (by positivity)) long)
  obtain ⟨v,hv,hz⟩ := cov z
  by_cases l : X < (period D v:ℝ)
  · exact zl v (mem_filter.mpr ⟨hv,l⟩) hz
  by_cases pv : (period D v).Prime
  · have hp := pv.mem_primeFactors (period_dvd D v) (NeZero.ne D)
    exact zp _ (mem_filter.mpr ⟨hp,not_lt.mp l⟩)
      (mem_biUnion.mpr ⟨v,mem_row.mpr ⟨(mem_moving.mp hv).1,rfl⟩,hz⟩)
  exact zc v (mem_filter.mpr ⟨hv,not_lt.mp l,pv⟩) hz

end
end Height.Work1
