module

public import Height.Round2
public import Height.Task6.ChangePairs

/-! Close both density contradictions. -/
@[expose] public section
noncomputable section
namespace Height.Work6

open MeasureTheory Finset
open scoped ENNReal Classical
local notation "𝕋" => UnitAddCircle

theorem marked_ordered_bound {d x : ℕ} {b : Vec d} {V : Speeds} {P : Finset Speeds}
    (hP : ∀ I ∈ P, I ⊆ V ∧ I.card = 2)
    (hcover : ∀ I ⊆ V, 2 ≤ I.card → I.card ≤ 3 →
      Model.Exceptional b x I → ∃ e ∈ P, e ⊆ I) :
    (V.offDiag.filter fun p => Model.Exceptional b x {p.1,p.2}).card ≤ 2*P.card := by
  have he : (V.offDiag.filter fun p => Model.Exceptional b x {p.1,p.2}) ⊆
      P.biUnion Finset.offDiag := by
    intro p hp
    obtain ⟨hp, hex⟩ := mem_filter.mp hp
    obtain ⟨h1,h2,hne⟩ := mem_offDiag.mp hp
    have hcard : ({p.1,p.2} : Speeds).card = 2 := by simp [hne]
    have hUV : ({p.1,p.2} : Speeds) ⊆ V := insert_subset h1 (singleton_subset_iff.mpr h2)
    obtain ⟨I,hI,his⟩ := hcover _ hUV (by omega) (by omega) hex
    have heq := eq_of_subset_of_card_le his (by rw [(hP I hI).2,hcard])
    exact mem_biUnion.mpr ⟨I,hI,mem_offDiag.mpr
      ⟨by simp [heq], by simp [heq], hne⟩⟩
  calc
    _ ≤ (P.biUnion Finset.offDiag).card := card_le_card he
    _ ≤ ∑ I ∈ P, I.offDiag.card := card_biUnion_le
    _ = ∑ _I ∈ P, 2 := sum_congr rfl fun I hI => by rw [offDiag_card, (hP I hI).2]
    _ = _ := by simp [Nat.mul_comm]

theorem rate_second_integrable (n : ℕ) (V : Speeds) {H : ℝ} (hH : 0 ≤ H) :
    Integrable (fun h : ℝ => (changeRate n V (h:𝕋))^2) (shiftMeasure H) := by
  let r (v : ℕ) (h : ℝ) := changeMass (blocked (n+1) v) (h:𝕋)
  have he (h : ℝ) : changeRate n V (h:𝕋)^2 = ∑ p ∈ V ×ˢ V, r p.1 h * r p.2 h := by
    rw [sum_product, pow_two, changeRate, sum_mul]
    simp only [r, mul_sum]
  simp_rw [he]
  exact integrable_finsetSum _ fun p _ => changeMass_prod_integrable n p.1 p.2 hH

theorem integrated_second_moment {n X J x d : ℕ} {V : Speeds} {β : ℝ} {b : Vec d}
    (p : Model.Params n X J β) (hx : X ≤ x) (hV : Valid (n+1) V)
    {P : Finset Speeds} (hP : ∀ I ∈ P, I ⊆ V ∧ I.card = 2)
    (hcover : ∀ I ⊆ V, 2 ≤ I.card → I.card ≤ 3 →
      Model.Exceptional b x I → ∃ e ∈ P, e ⊆ I)
    (hPs : (P.card : ℝ) ≤ Model.alpha * n^2) {H : ℝ} (hH : 0 < H) :
    (∑ ij ∈ V.offDiag, (sampleMeasure H).real (surviving n V ij.1 ∩ surviving n V ij.2)) ≤
      (∫ h : ℝ, (changeRate n V (h:𝕋))^2 ∂shiftMeasure H) + (n:ℝ)^2*(n:ℝ)⁻¹^12 +
        64*Model.alpha := by
  have : IsFiniteMeasure (shiftMeasure H) := ⟨by rw [shiftMeasure_univ hH.le]; simp⟩
  let r (v : ℕ) (h : ℝ) := changeMass (blocked (n+1) v) (h:𝕋)
  let w : ℝ := 2/(n+1:ℝ)
  let bad := V.offDiag.filter fun ij => Model.Exceptional b x {ij.1,ij.2}
  have hcard : V.card = n := by have := hV.2; omega
  have hv (ij : ℕ × ℕ) (hi : ij ∈ V.offDiag) :
      (sampleMeasure H).real (surviving n V ij.1 ∩ surviving n V ij.2) ≤
        (∫ h, r ij.1 h * r ij.2 h ∂shiftMeasure H) + (n:ℝ)⁻¹^12 +
          if ij ∈ bad then 8*w^2 else 0 := by
    obtain ⟨h1,h2,hne⟩ := mem_offDiag.mp hi
    by_cases he : Model.Exceptional b x {ij.1,ij.2}
    · have hb : ij ∈ bad := mem_filter.mpr ⟨hi, he⟩
      rw [ite_eq_left hb]
      have hp := surviving_pair_upper p.large hV.1 h1 h2 hne hH
      exact hp.trans (le_add_of_nonneg_left (add_nonneg
        (integral_nonneg fun _ => mul_nonneg measureReal_nonneg measureReal_nonneg)
        (by positivity)))
    · have hb : ij ∉ bad := fun h => he (mem_filter.mp h).2
      rw [ite_eq_right hb, add_zero]
      exact surviving_pair_nonexceptional p hx (hV.1 _ h1) (hV.1 _ h2) hne he hH.le
  have hbEq : V.offDiag.filter (· ∈ bad) = bad := by
    ext a
    simp only [bad, mem_filter]
    tauto
  have hsum := sum_le_sum hv
  rw [sum_add_distrib, sum_add_distrib, ← sum_filter, hbEq,
    sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul] at hsum
  have hg : (∑ ij ∈ V.offDiag, ∫ h, r ij.1 h * r ij.2 h ∂shiftMeasure H) ≤
      ∫ h : ℝ, (changeRate n V (h:𝕋))^2 ∂shiftMeasure H := by
    rw [← integral_finsetSum _ (fun ij _ => changeMass_prod_integrable n ij.1 ij.2 hH.le)]
    apply integral_mono (integrable_finsetSum _ fun ij _ =>
      changeMass_prod_integrable n ij.1 ij.2 hH.le) (rate_second_integrable n V hH.le)
    intro h
    calc
      _ ≤ ∑ ij ∈ V ×ˢ V, r ij.1 h * r ij.2 h :=
        sum_le_sum_of_subset_of_nonneg (fun a ha =>
          mem_product.mpr ⟨(mem_offDiag.mp ha).1, (mem_offDiag.mp ha).2.1⟩) fun _ _ _ =>
          mul_nonneg measureReal_nonneg measureReal_nonneg
      _ = _ := by
        change (∑ ij ∈ V ×ˢ V, r ij.1 h * r ij.2 h) = (∑ v ∈ V, r v h)^2
        rw [sum_product, pow_two, sum_mul]
        simp only [mul_sum]
  have hc : ((V.offDiag.card : ℕ) : ℝ)*(n:ℝ)⁻¹^12 ≤ (n:ℝ)^2*(n:ℝ)⁻¹^12 := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast (show V.offDiag.card ≤ n^2 by rw [offDiag_card, hcard, pow_two]; omega)
  have hd : (bad.card : ℝ) ≤ 2*(Model.alpha * n^2) := by
    have h' : (bad.card : ℝ) ≤ 2*(P.card : ℝ) := by exact_mod_cast marked_ordered_bound hP hcover
    linarith only [hPs,h']
  have hn : (n:ℝ)*w ≤ 2 := by dsimp [w]; rw [← mul_div_assoc, div_le_iff₀ (by positivity)]; linarith
  have hb : (bad.card : ℝ)*(8*w^2) ≤ 64*Model.alpha := calc
    _ ≤ (2*(Model.alpha * n^2))*(8*w^2) := by gcongr
    _ = 16*Model.alpha*((n:ℝ)*w)^2 := by ring
    _ ≤ 16*Model.alpha*2^2 := by
      apply mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by dsimp [w]; positivity) hn _) 
      norm_num [Model.alpha]
    _ = _ := by ring
  linarith only [hsum,hg,hc,hb]

theorem small_deficit_change {n X J x d : ℕ} {V : Speeds} {β : ℝ} (b : Vec d)
    (p : Model.Params n X J β) (hV : Valid (n+1) V) (hc : WeakCover (n+1) V) (hx : X ≤ x)
    {P : Finset Speeds} (hP : ∀ I ∈ P, I ⊆ V ∧ I.card = 2)
    (hcover : ∀ I ⊆ V, 2 ≤ I.card → I.card ≤ 3 →
      Model.Exceptional b x I → ∃ e ∈ P, e ⊆ I)
    (hPs : (P.card : ℝ) ≤ Model.alpha*n^2)
    (hΔ : 2*n/(n+1:ℝ) - (∑ v ∈ V, volume.real (retained n V v)) < 1/64) :
    22/100 ≤ ∫ t, cubicAt b x n V P t := by
  obtain ⟨H,hH,_,hR,hAvg⟩ := changeRate_first_time p.large hV
  let r (h : ℝ) := changeRate n V (h:𝕋)
  let Δ := 2*n/(n+1:ℝ) - ∑ v ∈ V, volume.real (retained n V v)
  have hn : 1 ≤ n := (by decide : 1 ≤ 2^32).trans p.large
  have hμ : IsFiniteMeasure (shiftMeasure H) := ⟨by rw [shiftMeasure_univ hH.le]; simp⟩
  have hrate : 1/4 ≤ ∫ h, r h ∂shiftMeasure H := by rwa [shift_integral hH]
  have hin (v : ℕ) :
      Integrable (fun h : ℝ => changeMass (blocked (n+1) v) (h:𝕋)) (shiftMeasure H) := by
    simpa only [rawChange_slice, changeMass] using sample_mass_integrable hH.le (rawChange_meas n v)
  have hir : Integrable r (shiftMeasure H) := integrable_finsetSum _ fun v _ => hin v
  have hsupport : ∀ᵐ h ∂shiftMeasure H, h ∈ Set.Icc (-H) H := by
    rw [shiftMeasure, ite_eq_right hH.ne']
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Icc) _
  have hr₂ : (∫ h, r h^2 ∂shiftMeasure H) ≤ (1/2)*(∫ h, r h ∂shiftMeasure H) := by
    rw [← integral_const_mul]
    apply integral_mono_ae (rate_second_integrable n V hH.le) (hir.const_mul _)
    filter_upwards [hsupport] with h hh
    have hr0 : 0 ≤ r h := sum_nonneg fun _ _ => measureReal_nonneg
    have hr1 := hR h hh
    nlinarith only [mul_nonneg hr0 (sub_nonneg.mpr hr1)]
  have hcount := integral_surviving_count hn hV hH.le
  have hmoment := integrated_second_moment p hx hV hP hcover hPs hH
  have hone := one_change_mass_lower (n := n) (V := V) hH.le
  have hprob := unusual_mass_of_single hn hV hH.le
  change _ - 2*Δ ≤ _ at hcount
  change (sampleMeasure H).real {s | changedCount n V s = 1} ≤
    2 * volume.real (unusual n V) + 2*Δ at hprob
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast ((by decide : 2 ≤ 2^32).trans p.large)
  have herror : (n:ℝ)^2*(n:ℝ)⁻¹^12 ≤ 1/1000 := by
    have hn10 : (1000:ℝ) ≤ (n:ℝ)^10 :=
      (by norm_num : (1000:ℝ) ≤ 2^10).trans (pow_le_pow_left₀ (by norm_num) hn' _)
    rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity),
      show (n:ℝ)^12 = (n:ℝ)^2 * (n:ℝ)^10 by ring]
    nlinarith only [mul_le_mul_of_nonneg_left hn10 (sq_nonneg (n:ℝ))]
  have hbound : (22/100:ℝ) ≤ 8 * volume.real (unusual n V) := by
    change Δ < 1/64 at hΔ
    dsimp [r] at hrate hr₂
    unfold Model.alpha at hmoment
    linarith only [hrate, hr₂, hcount, hmoment, hone, hprob, hΔ, herror]
  have hpoint (t : 𝕋) :
      (8:ℝ)*(unusual n V).indicator 1 t ≤ cubicAt b x n V P t := by
    have hne : (active n V t).card ≠ 0 := by
      intro hz
      obtain ⟨v,hv,ht⟩ := (retained_union (n := n) hV.1 t).mpr (hc t)
      exact (mem_emptyActive.mp (show t ∈ emptyActive n V from hz) v hv) ht
    have hl := cubicAt_lower (n := n) hP hcover t
    by_cases hu : t ∈ unusual n V
    · have hf : ¬ ((active n V t).card = 1 ∨ (active n V t).card = 4) := by
        change _ ≠ 1 ∧ _ ≠ 4 at hu
        tauto
      simpa [Set.indicator_of_mem hu, hne, hf] using hl
    · have hf : (active n V t).card = 1 ∨ (active n V t).card = 4 := by
        change ¬ (_ ≠ 1 ∧ _ ≠ 4) at hu
        tauto
      simpa [Set.indicator_of_notMem hu, hne, hf] using hl
  refine hbound.trans ?_
  rw [← integral_indicator_one (unusual_meas n V), ← integral_const_mul]
  exact integral_mono ((integrable_const _).indicator (unusual_meas ..) |>.const_mul _)
    (integrable_cubicAt ..) hpoint

theorem result : Height.Task6 := by
  intro n X J x d β V B b p hV hc hBV hrep hd hx hf
  constructor
  · intro hB
    subst B
    apply first_round_of_change b p hV hc hrep hd hx hf zero_overlap
    intro P hP hcover hPs hΔ
    exact small_deficit_change b p hV hc hx hP hcover hPs hΔ
  · intro hB hav
    exact later_round b p hV hc hBV hrep hd hx hf hB hav zero_overlap

end Height.Work6
