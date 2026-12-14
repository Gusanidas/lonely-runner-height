module

public import Height.Task6.Rounds
public import Height.Task6.Profile

/-! The first hitting time in the change-count argument and the scalar
contradictions for the first round. -/
@[expose] public section
noncomputable section
namespace Height.Work6

open MeasureTheory Finset
open scoped Classical

/-- A continuous change function reaches the threshold at a first positive
time. Subadditivity gives the lower bound for the symmetric shift average. -/
theorem first_threshold {r : ℝ → ℝ} (hr : Continuous r) (hzero : r 0 = 0)
    (heven : Function.Even r) (hsub : ∀ s t, r (s+t) ≤ r s+r t)
    {a : ℝ} (ha : 0 < a) (hra : 1/2 ≤ r a) :
    ∃ h : ℝ, 0 < h ∧ r h = 1/2 ∧ (∀ u ∈ Set.Icc (-h) h, r u ≤ 1/2) ∧
      1/4 ≤ intervalAverage r h 0 := by
  let S := Set.Icc 0 a ∩ r ⁻¹' Set.Ici (1/2)
  have hS : IsCompact S := isCompact_Icc.inter_right (isClosed_Ici.preimage hr)
  have hSa : a ∈ S := ⟨⟨ha.le, le_rfl⟩, hra⟩
  obtain ⟨h, hhS, hmin⟩ := hS.exists_isMinOn ⟨a,hSa⟩ continuous_id.continuousOn
  have h0 : 0 < h := by
    refine lt_of_le_of_ne hhS.1.1 ?_
    intro hh
    have hh' : (1:ℝ)/2 ≤ r h := hhS.2
    rw [← hh, hzero] at hh'
    norm_num at hh'
  have hbelow (u : ℝ) (hu : 0 ≤ u) (huh : u < h) : r u < 1/2 := by
    by_contra! hn
    exact (hmin (show u ∈ S from ⟨⟨hu, huh.le.trans hhS.1.2⟩, hn⟩)).not_gt huh
  have hre : r h = 1/2 := by
    have hge : (1:ℝ)/2 ≤ r h := hhS.2
    have hmem : (1/2 : ℝ) ∈ r '' Set.Icc 0 h :=
      intermediate_value_Icc h0.le hr.continuousOn (by rw [hzero]; exact ⟨by norm_num, hge⟩)
    obtain ⟨u, hu, heq⟩ := hmem
    have he : u = h := le_antisymm hu.2 (le_of_not_gt fun huh => (hbelow u hu.1 huh).ne heq)
    rwa [he] at heq
  have hbound (u : ℝ) (hu : 0 ≤ u) (huh : u ≤ h) : r u ≤ 1/2 := by
    rcases huh.eq_or_lt with rfl | hl
    · exact hre.le
    · exact (hbelow u hu hl).le
  refine ⟨h, h0, hre, ?_, ?_⟩
  · intro u hu
    rcases le_total 0 u with hp | hn
    · exact hbound u hp hu.2
    · rw [← heven]
      exact hbound (-u) (by linarith) (by linarith [hu.1])
  · have hflip : (∫ y in (0:ℝ)..h, r (h-y)) = ∫ y in (0:ℝ)..h, r y := by
      rw [intervalIntegral.integral_comp_sub_left, sub_self, sub_zero]
    have hsum : (h:ℝ)/2 ≤ 2*(∫ y in (0:ℝ)..h, r y) := by
      have hle : (∫ y in (0:ℝ)..h, (1/2:ℝ)) ≤ ∫ y in (0:ℝ)..h, r y + r (h-y) := by
        apply intervalIntegral.integral_mono_on h0.le (continuous_const.intervalIntegrable ..)
          ((hr.add (hr.comp (continuous_const.sub continuous_id))).intervalIntegrable ..)
        intro y _
        simpa [show y+(h-y)=h by ring, hre] using hsub y (h-y)
      have hrf : IntervalIntegrable (fun y => r (h-y)) volume 0 h :=
        (hr.comp (continuous_const.sub continuous_id)).intervalIntegrable ..
      rw [intervalIntegral.integral_add (hr.intervalIntegrable ..) hrf, hflip] at hle
      simpa [intervalIntegral.integral_const, smul_eq_mul, div_eq_mul_inv, two_mul] using hle
    have hneg : (∫ y in -h..(0:ℝ), r y) = ∫ y in (0:ℝ)..h, r y := by
      have he := (intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := h) r).symm
      rw [neg_zero, show (fun x : ℝ => r (-x)) = r from funext heven] at he
      exact he
    rw [intervalAverage, ite_eq_right h0.ne', zero_sub, zero_add,
      ← intervalIntegral.integral_add_adjacent_intervals (hr.intervalIntegrable (a := -h) (b := 0))
        (hr.intervalIntegrable (a := 0) (b := h)), hneg,
      le_div_iff₀ (by positivity)]
    linarith

theorem no_exceptional_singleton_empty {n d x : ℕ} {V : Speeds} (b : Vec d)
    (hV : Valid (n+1) V) (hb : Model.Represents ∅ b x) :
    d = 0 ∧ ∀ v ∈ V, ¬ Model.Exceptional b x {v} := by
  have hd : d = 0 := by
    by_contra hn
    obtain ⟨v, hv, _⟩ := hb.1 ⟨0, Nat.pos_of_ne_zero hn⟩
    exact notMem_empty v hv
  refine ⟨hd, fun v hv ⟨h, c, hne, _, _, he⟩ => ?_⟩
  subst d
  have hv' : (v : ℤ) ≠ 0 := by exact_mod_cast (hV.1 v hv).ne'
  obtain ⟨u, hu, hhu⟩ := hne
  simp only [mem_singleton] at hu
  subst u
  exact (mul_ne_zero hhu hv') (by simpa [dot] using he)

private theorem first_round_scalar {n X J : ℕ} {β Δ Y : ℝ}
    (p : Model.Params n X J β) (hΔ : 0 ≤ Δ)
    (hupper : Y ≤ 3*(2*n/(n+1:ℝ)-Δ)^3 - 19*(2*n/(n+1:ℝ)-Δ)^2 +
      52*(2*n/(n+1:ℝ)-Δ)-52+76/(n+1:ℝ)+1064*Model.alpha+204*β)
    (hcover : 0 ≤ Y) (hchange : Δ < 1/64 → 22/100 ≤ Y) : False := by
  have hn : (4294967296:ℝ) ≤ n := by exact_mod_cast p.large
  have hb : β ≤ 1/10000000000 := by have := p.small; unfold Model.eta at this; linarith
  have hN : (0:ℝ) < n+1 := by positivity
  let z : ℝ := Δ+2/(n+1:ℝ)
  have hz : 0 ≤ z := add_nonneg hΔ (by positivity)
  have hs : 2*n/(n+1:ℝ)-Δ = 2-z := by
    dsimp [z]
    field_simp
    ring
  rw [hs] at hupper
  have hsmall : 76/(n+1:ℝ) ≤ 1/1000 := by
    rw [div_le_iff₀ hN]
    linarith only [hn]
  have hlt : Y < -12*Δ + 146/1000 := by
    have hzd : Δ ≤ z := by exact le_add_of_nonneg_right (by positivity)
    unfold Model.alpha at hupper
    nlinarith only [hupper, hsmall, hb, hzd, sq_nonneg z, pow_nonneg hz 3]
  by_cases h : Δ < 1/64
  · linarith only [hchange h, hlt, hΔ]
  · linarith only [le_of_not_gt h, hcover, hlt]

/-- The expectation argument for the first round, conditional on the
single-change lower bound in the small-deficit range. -/
theorem first_round_of_change {n X J x d : ℕ} {β : ℝ} {V : Speeds} (b : Vec d)
    (p : Model.Params n X J β) (hV : Valid (n+1) V) (hc : WeakCover (n+1) V)
    (hrep : Model.Represents ∅ b x) (hd : d ≤ Model.dim β J)
    (hx : X ≤ x) (hf : FreeTo b (2^(x^114))) (hover : ZeroOverlap)
    (hchange : ∀ (P : Finset Speeds), (∀ I ∈ P, I ⊆ V ∧ I.card = 2) →
      (∀ I ⊆ V, 2 ≤ I.card → I.card ≤ 3 →
        Model.Exceptional b x I → ∃ e ∈ P, e ⊆ I) →
      (P.card : ℝ) ≤ Model.alpha*n^2 →
      2*n/(n+1:ℝ) - (∑ v ∈ V, volume.real (retained n V v)) < 1/64 →
      22/100 ≤ ∫ t, cubicAt b x n V P t) :
    Model.Rich b x n V Model.alpha := by
  intro P hP hpc
  by_contra! hsz
  let s := ∑ v ∈ V, volume.real (retained n V v)
  let Δ := 2*n/(n+1:ℝ) - s
  have hn : 1 ≤ n := (by decide : 1 ≤ 2^32).trans p.large
  have hs : s ≤ 2*n/(n+1:ℝ) := calc
    _ ≤ ∑ _v ∈ V, 2/(n+1:ℝ) := sum_le_sum fun v hv =>
      by simpa using retained_mass_le hn (hV.1 v hv)
    _ = _ := by
      have hcV : V.card = n := by have := hV.2; omega
      simp [hcV]
      ring
  have hE : avoiding (n+1) ∅ = Set.univ := by simp [avoiding]
  have hmass : avoidance (n+1) ∅ = 1 := by
    rw [← avoiding_mass, hE]
    simp [measureReal_def]
  have hupper := integrated_cubic_upper b P p hV (empty_subset _) Subset.rfl hrep hd hx hf
    hP hpc hsz (no_exceptional_singleton_empty b hV hrep).2 hover
  rw [hE, Measure.restrict_univ, hmass] at hupper
  dsimp only at hupper
  rw [one_mul] at hupper
  have hfull (t : UnitAddCircle) : (active n V t).card ≠ 0 := by
    intro ht
    obtain ⟨v, hv, hret⟩ := (retained_union (n := n) hV.1 t).mpr (hc t)
    exact (mem_emptyActive.mp (show t ∈ emptyActive n V from ht) v hv) hret
  have hY : 0 ≤ ∫ t, cubicAt b x n V P t := by
    apply integral_nonneg
    intro t
    change (0:ℝ) ≤ cubicAt b x n V P t
    have hh := cubicAt_lower (n := n) hP hpc t
    simp only [ite_eq_right (hfull t), sub_zero] at hh
    split at hh <;> linarith
  apply first_round_scalar p (Δ := Δ) (Y := ∫ t, cubicAt b x n V P t)
    (sub_nonneg.mpr hs) _ hY (hchange P hP hpc hsz)
  convert hupper using 2; dsimp [Δ, s]; ring

end Height.Work6
