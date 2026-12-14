module

public import Height.Task6.Moments
public import Height.Task6.Transfer

/-! Application of the cubic inequality to a covered speed set. -/
@[expose] public section
noncomputable section
namespace Height.Work6

open MeasureTheory Finset
open scoped Classical
local notation "𝕋" => UnitAddCircle

def active (n : ℕ) (U : Speeds) (t : 𝕋) : Speeds :=
  U.filter fun v => t ∈ retained n U v

def eventCount (n : ℕ) (U : Speeds) (F : Finset Speeds) (t : 𝕋) : ℝ :=
  ∑ I ∈ F, (simultaneous n U I).indicator (fun _ => (1:ℝ)) t

theorem mem_simultaneous {n : ℕ} {U I : Speeds} {t : 𝕋} :
    t ∈ simultaneous n U I ↔ ∀ v ∈ I, t ∈ retained n U v := by
  simp [simultaneous]

theorem simultaneous_singleton (n : ℕ) (U : Speeds) (v : ℕ) :
    simultaneous n U {v} = retained n U v := by
  ext; simp [mem_simultaneous]

theorem eventCount_eq (n : ℕ) (U : Speeds) (F : Finset Speeds) (t : 𝕋) :
    eventCount n U F t = ((F.filter (fun I => t ∈ simultaneous n U I)).card : ℝ) := by
  rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
  apply sum_congr rfl
  intro I _
  simp [Set.indicator_apply]

theorem active_subset (n : ℕ) (U : Speeds) (t : 𝕋) : active n U t ⊆ U :=
  filter_subset _ _

theorem simultaneous_iff_subset_active {n : ℕ} {U I : Speeds} {t : 𝕋}
    (hI : I ⊆ U) : t ∈ simultaneous n U I ↔ I ⊆ active n U t := by
  rw [mem_simultaneous]
  constructor
  · exact fun h v hv => mem_filter.mpr ⟨hI hv, h v hv⟩
  · exact fun h v hv => (mem_filter.mp (h hv)).2

theorem powersetCard_active (n : ℕ) (U : Speeds) (t : 𝕋) (k : ℕ) :
    ((U.powersetCard k).filter fun I => t ∈ simultaneous n U I) =
      (active n U t).powersetCard k := by
  ext I
  simp only [mem_filter, mem_powersetCard]
  exact ⟨fun ⟨⟨hs, hc⟩, ht⟩ => ⟨(simultaneous_iff_subset_active hs).mp ht, hc⟩,
    fun ⟨hs, hc⟩ => ⟨⟨hs.trans (active_subset _ _ _), hc⟩,
      (simultaneous_iff_subset_active (hs.trans (active_subset _ _ _))).mpr hs⟩⟩

def cubicAt {d : ℕ} (b : Vec d) (x n : ℕ) (U : Speeds) (P : Finset Speeds) (t : 𝕋) : ℝ :=
  18 * eventCount n U ((U.powersetCard 3).filter (fun I => ¬ Model.Exceptional b x I)) t -
  38 * eventCount n U (U.powersetCard 2) t +
  52 * eventCount n U (U.powersetCard 1) t - 52 +
  114 * eventCount n U P t

theorem cubicAt_lower {d x n : ℕ} {b : Vec d} {U : Speeds} {P : Finset Speeds}
    (hP : ∀ I ∈ P, I ⊆ U ∧ I.card = 2)
    (hcover : ∀ I ⊆ U, 2 ≤ I.card → I.card ≤ 3 →
      Model.Exceptional b x I → ∃ e ∈ P, e ⊆ I) (t : 𝕋) :
    (if (active n U t).card = 1 ∨ (active n U t).card = 4 then 0 else 8 : ℝ) -
      (if (active n U t).card = 0 then 60 else 0) ≤ cubicAt b x n U P t := by
  have htri :
      (((U.powersetCard 3).filter (fun I => ¬ Model.Exceptional b x I)).filter
      fun I => t ∈ simultaneous n U I) =
        ((active n U t).powersetCard 3).filter (fun I => ¬ Model.Exceptional b x I) := by
    rw [← powersetCard_active]
    ext I
    simp only [mem_filter]
    tauto
  have hp : (P.filter fun I => t ∈ simultaneous n U I) =
      P.filter fun I => I ⊆ active n U t := by
    ext I
    simp only [mem_filter]
    exact and_congr_right fun hi => simultaneous_iff_subset_active (hP I hi).1
  simp only [cubicAt, eventCount_eq, htri, hp, powersetCard_active, card_powersetCard,
    Nat.choose_one_right]
  apply cubic_lower
  exact triple_count (active_subset n U t) hcover (fun _ h => (hP _ h).2)

theorem integrable_eventCount (n : ℕ) (U : Speeds) (F : Finset Speeds)
    {μ : Measure 𝕋} [IsFiniteMeasure μ] : Integrable (eventCount n U F) μ :=
  integrable_finsetSum _ fun I _ =>
    (integrable_const (1:ℝ)).indicator (measurable_simultaneous n U I)

theorem integral_eventCount (n : ℕ) (U : Speeds) (F : Finset Speeds)
    {μ : Measure 𝕋} [IsFiniteMeasure μ] :
    (∫ t, eventCount n U F t ∂μ) = ∑ I ∈ F, μ.real (simultaneous n U I) := by
  unfold eventCount
  rw [integral_finsetSum]
  · exact sum_congr rfl fun I _ => integral_indicator_one (measurable_simultaneous n U I)
  · exact fun I _ => (integrable_const (1:ℝ)).indicator (measurable_simultaneous n U I)

theorem integral_cubicAt {d : ℕ} (b : Vec d) (x n : ℕ) (U : Speeds) (P : Finset Speeds)
    {μ : Measure 𝕋} [IsFiniteMeasure μ] :
    (∫ t, cubicAt b x n U P t ∂μ) =
      let joint I := μ.real (simultaneous n U I)
      18 * (∑ I ∈ (U.powersetCard 3).filter (fun I => ¬ Model.Exceptional b x I), joint I) -
      38 * (∑ I ∈ U.powersetCard 2, joint I) + 52 * (∑ v ∈ U, joint {v}) -
      52 * μ.real Set.univ + 114 * (∑ I ∈ P, joint I) := by
  let good := (U.powersetCard 3).filter (fun I => ¬ Model.Exceptional b x I)
  have h₃ : Integrable (fun t => (18:ℝ)*eventCount n U good t) μ :=
    (integrable_eventCount ..).const_mul _
  have h₂ : Integrable (fun t => (38:ℝ)*eventCount n U (U.powersetCard 2) t) μ :=
    (integrable_eventCount ..).const_mul _
  have h₁ : Integrable (fun t => (52:ℝ)*eventCount n U (U.powersetCard 1) t) μ :=
    (integrable_eventCount ..).const_mul _
  have hp : Integrable (fun t => (114:ℝ)*eventCount n U P t) μ :=
    (integrable_eventCount ..).const_mul _
  have hc : Integrable (fun _ : 𝕋 => (52:ℝ)) μ := integrable_const _
  change (∫ t, ((fun t : 𝕋 => (18:ℝ)*eventCount n U good t) -
    (fun t : 𝕋 => (38:ℝ)*eventCount n U (U.powersetCard 2) t) +
    (fun t : 𝕋 => (52:ℝ)*eventCount n U (U.powersetCard 1) t) -
    (fun _ : 𝕋 => (52:ℝ))) t + 114 * eventCount n U P t ∂μ) = _
  have hstep := integral_sub ((h₃.sub h₂).add h₁) hc
  have hstep' := integral_add (h₃.sub h₂) h₁
  have hstep'' := integral_sub h₃ h₂
  simp only [Pi.sub_apply, Pi.add_apply] at hstep hstep' hstep''
  rw [integral_add (((h₃.sub h₂).add h₁).sub hc) hp]
  simp only [Pi.sub_apply, Pi.add_apply]
  rw [hstep, hstep', hstep'']
  simp only [integral_const_mul, integral_eventCount, integral_const, smul_eq_mul,
    powersetCard_one, sum_map, Function.Embedding.coeFn_mk]
  ring

theorem integrable_cubicAt {d : ℕ} (b : Vec d) (x n : ℕ) (U : Speeds) (P : Finset Speeds)
    {μ : Measure 𝕋} [IsFiniteMeasure μ] : Integrable (cubicAt b x n U P) μ :=
  ((((integrable_eventCount ..).const_mul _).sub ((integrable_eventCount ..).const_mul _)).add
    ((integrable_eventCount ..).const_mul _)).sub (integrable_const _) |>.add
      ((integrable_eventCount ..).const_mul _)

/-- The zero-shift statement needed in both rounds. -/
def ZeroOverlap : Prop :=
  ∀ {n : ℕ} {U : Speeds}, 2^32 ≤ n → Positive U → ∀ P ⊆ U, P.card = 2 →
    volume.real (simultaneous n U P) ≤ 2 * (2/(n+1:ℝ))^2

theorem integrated_cubic_upper {n X J x d : ℕ} {β γ : ℝ} {V B U : Speeds}
    (b : Vec d) (P : Finset Speeds) (p : Model.Params n X J β)
    (hV : Valid (n+1) V) (hBV : B ⊆ V) (hUV : U ⊆ V)
    (hrep : Model.Represents B b x) (hd : d ≤ Model.dim β J) (hx : X ≤ x)
    (hf : FreeTo b (2^(x^114))) (hP : ∀ I ∈ P, I ⊆ U ∧ I.card = 2)
    (hcover : ∀ I ⊆ U, 2 ≤ I.card → I.card ≤ 3 →
      Model.Exceptional b x I → ∃ e ∈ P, e ⊆ I)
    (hγ : (P.card : ℝ) ≤ γ * n^2) (hsingle : ∀ v ∈ U, ¬ Model.Exceptional b x {v})
    (hover : ZeroOverlap) :
    let s := ∑ v ∈ U, volume.real (retained n U v)
    (∫ t in avoiding (n+1) B, cubicAt b x n U P t) ≤
      avoidance (n+1) B * (3*s^3-19*s^2+52*s-52+76/(n+1:ℝ)) + 1064*γ + 204*β := by
  let E := avoiding (n+1) B
  have hE : MeasurableSet E := measurable_avoiding _ _
  have hj (I : Speeds) : (volume.restrict E).real (simultaneous n U I) =
      volume.real (E ∩ simultaneous n U I) := by
    rw [measureReal_restrict_apply (measurable_simultaneous ..), Set.inter_comm]
  have hB : (volume.restrict E).real Set.univ = avoidance (n+1) B := by
    rw [measureReal_restrict_apply MeasurableSet.univ, Set.univ_inter, avoiding_mass]
  have hn : U.card ≤ n := (card_le_card hUV).trans (by have := hV.2; omega)
  have hn' : 1 ≤ n := (by decide : 1 ≤ 2^32).trans p.large
  have hb : avoidance (n+1) B ∈ Set.Icc (0:ℝ) 1 := by
    refine ⟨measureReal_nonneg, ?_⟩
    exact (measureReal_mono (Set.subset_univ _) (μ := (volume : Measure 𝕋))).trans
      (by simp [measureReal_def])
  have hm (I : Speeds) (hi : I ∈ U.powersetCard 2) (he : Model.Exceptional b x I) : I ∈ P := by
    obtain ⟨hIU, hc⟩ := mem_powersetCard.mp hi
    obtain ⟨e, hep, hes⟩ := hcover I hIU (by omega) (by omega) he
    have hi' : e = I := eq_of_subset_of_card_le hes (by rw [(hP e hep).2, hc])
    rwa [← hi']
  have hpv (v : ℕ) (hv : v ∈ U) : volume.real (retained n U v) ∈ Set.Icc 0 (2/(n+1:ℝ)) := by
    exact ⟨measureReal_nonneg, by simpa using retained_mass_le hn' (hV.1 v (hUV hv))⟩
  have hpairs (I : Speeds) (hi : I ∈ P) :
      (volume.restrict E).real (simultaneous n U I) ≤ 2*(2/(n+1:ℝ))^2 := by
    rw [hj]
    exact (measureReal_mono Set.inter_subset_right).trans
      (hover p.large (fun v hv => hV.1 v (hUV hv)) I (hP I hi).1 (hP I hi).2)
  have ht (I : Speeds) (hIU : I ⊆ U) (hI1 : 1 ≤ I.card) (hI3 : I.card ≤ 3)
      (he : ¬ Model.Exceptional b x I) := transfer b p hV hBV hUV hIU hI1 hI3 hrep hd hx hf he
  rw [integral_cubicAt, hB]
  exact expected_cubic_upper U P (fun v => volume.real (retained n U v))
    (fun I => (volume.restrict E).real (simultaneous n U I)) _ β γ hn' hn hb p.beta.le
    hγ hpv (fun _ => measureReal_nonneg) hpairs hm
    (fun I hIU h1 h3 he => by simpa only [hj, Nat.cast_add, Nat.cast_one] using ht I hIU h1 h3 he)
    hsingle

def emptyActive (n : ℕ) (U : Speeds) : Set 𝕋 := {t | (active n U t).card = 0}

theorem mem_emptyActive {n : ℕ} {U : Speeds} {t : 𝕋} :
    t ∈ emptyActive n U ↔ ∀ v ∈ U, t ∉ retained n U v := by
  change (active n U t).card = 0 ↔ _
  simp [active, card_eq_zero, filter_eq_empty_iff]

theorem measurable_emptyActive (n : ℕ) (U : Speeds) : MeasurableSet (emptyActive n U) := by
  have h : emptyActive n U = ⋂ v : ↥U, (retained n U v)ᶜ := by
    ext; simp [mem_emptyActive]
  rw [h]
  exact MeasurableSet.iInter fun _ => (measurable_retained ..).compl

theorem integrated_cubic_lower {d n x : ℕ} {b : Vec d} {U : Speeds} {P : Finset Speeds}
    (hP : ∀ I ∈ P, I ⊆ U ∧ I.card = 2)
    (hcover : ∀ I ⊆ U, 2 ≤ I.card → I.card ≤ 3 →
      Model.Exceptional b x I → ∃ e ∈ P, e ⊆ I) (E : Set 𝕋) :
    -60 * (volume.restrict E).real (emptyActive n U) ≤
      ∫ t in E, cubicAt b x n U P t := by
  rw [← integral_indicator_one (μ := volume.restrict E) (measurable_emptyActive n U),
    ← integral_const_mul]
  apply integral_mono ((integrable_const _).indicator (measurable_emptyActive ..) |>.const_mul _)
    (integrable_cubicAt ..)
  intro t
  change (-60 : ℝ) * (emptyActive n U).indicator (fun _ => 1) t ≤ _
  have hl := cubicAt_lower (n := n) hP hcover t
  by_cases h0 : (active n U t).card = 0
  · have ht : t ∈ emptyActive n U := h0
    rw [Set.indicator_of_mem ht]
    simp [h0] at hl
    linarith
  · have ht : t ∉ emptyActive n U := h0
    rw [Set.indicator_of_notMem ht, mul_zero]
    by_cases h14 : (active n U t).card = 1 ∨ (active n U t).card = 4
    · simpa [h0, h14] using hl
    · simp [h0, h14] at hl
      linarith

theorem later_round {n X J x d : ℕ} {β : ℝ} {V B : Speeds} (b : Vec d)
    (p : Model.Params n X J β) (hV : Valid (n+1) V) (hc : WeakCover (n+1) V)
    (hBV : B ⊆ V) (hrep : Model.Represents B b x) (hd : d ≤ Model.dim β J)
    (hx : X ≤ x) (hf : FreeTo b (2^(x^114))) (hB : Model.alpha * n ≤ B.card)
    (hav : Model.eta β < avoidance (n+1) B) (hover : ZeroOverlap) :
    let A := Model.singles b x (V \ B)
    10*β*n ≤ A.card ∨ Model.Rich b x n ((V \ B) \ A) β := by
  let A := Model.singles b x (V \ B)
  let U := (V \ B) \ A
  let E := avoiding (n+1) B
  have hUVB : U ⊆ V \ B := sdiff_subset
  have hUV : U ⊆ V := hUVB.trans sdiff_subset
  have hAVB : A ⊆ V \ B := filter_subset _ _
  have hAV : A ⊆ V := hAVB.trans sdiff_subset
  change 10*β*n ≤ A.card ∨ Model.Rich b x n U β
  by_cases hA : 10*β*n ≤ A.card
  · exact .inl hA
  refine .inr ?_
  intro P hP hcover
  by_contra! hPsize
  have hsng (v : ℕ) (hv : v ∈ U) : ¬ Model.Exceptional b x {v} := fun he =>
    (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨hUVB hv, he⟩)
  have hzero : E ∩ emptyActive n U ⊆ ⋃ v ∈ A, blocked (n+1) v := by
    rintro t ⟨htE, htU⟩
    obtain ⟨v, hvV, hv⟩ := hc t
    have htEv : v ∉ B := fun hvB => htE v hvB hv
    have hvVB : v ∈ V \ B := mem_sdiff.mpr ⟨hvV, htEv⟩
    have hvA : v ∈ A := by
      by_contra hnA
      have hU := retained_union (n := n) (fun u hu => hV.1 u (hUV hu)) t
      obtain ⟨u, hu, htu⟩ := hU.mpr ⟨v, mem_sdiff.mpr ⟨hvVB, hnA⟩, hv⟩
      exact (mem_emptyActive.mp htU u hu) htu
    exact Set.mem_iUnion₂.mpr ⟨v, hvA, hv⟩
  have hn : 2^32 ≤ n := p.large
  have hn' : 1 ≤ n := (by decide : 1 ≤ 2^32).trans hn
  have hnR : (4294967296:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have hmass : (volume.restrict E).real (emptyActive n U) ≤ 20*β := by
    rw [measureReal_restrict_apply (measurable_emptyActive ..), Set.inter_comm]
    calc
      _ ≤ volume.real (⋃ v ∈ A, blocked (n+1) v) := measureReal_mono hzero (measure_ne_top _ _)
      _ ≤ ∑ v ∈ A, volume.real (blocked (n+1) v) := measureReal_biUnion_finset_le _ _
      _ = (A.card : ℝ)*(2/(n+1:ℝ)) := by
        rw [sum_congr rfl (fun v hv => blocked_mass (by omega) (hV.1 v (hAV hv)))]
        simp
      _ ≤ (10*β*n)*(2/(n+1:ℝ)) := by gcongr; exact le_of_not_ge hA
      _ ≤ _ := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith only [p.beta]
  let s := ∑ v ∈ U, volume.real (retained n U v)
  have hsize : U.card + B.card ≤ n := by
    have hs := card_sdiff_add_card_eq_card hBV
    have hu := card_le_card hUVB
    have hv := hV.2
    omega
  have hs : s ≤ 2*(1-Model.alpha) := by
    have hsn : (U.card : ℝ) + B.card ≤ n := by exact_mod_cast hsize
    have ha : (0:ℝ) ≤ 1-Model.alpha := by norm_num [Model.alpha]
    calc
      _ ≤ (U.card : ℝ)*(2/(n+1:ℝ)) := calc
        _ ≤ ∑ _v ∈ U, 2/(n+1:ℝ) := sum_le_sum fun v hv =>
          by simpa using retained_mass_le hn' (hV.1 v (hUV hv))
        _ = _ := by simp
      _ ≤ ((1-Model.alpha)*n)*(2/(n+1:ℝ)) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith only [hsn, hB]
      _ ≤ _ := by
        rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
        nlinarith only [ha]
  have hhigh := integrated_cubic_upper b P p hV hBV hUV hrep hd hx hf hP hcover hPsize hsng hover
  have hlow := integrated_cubic_lower (n := n) hP hcover E
  have hpoly : 3*s^3-19*s^2+52*s-52+76/(n+1:ℝ) ≤ -23*Model.alpha := by
    have h76 : 76/(n+1:ℝ) ≤ Model.alpha := by
      rw [div_le_iff₀ (by positivity)]
      unfold Model.alpha
      linarith only [hnR]
    have hz : (0:ℝ) ≤ 2-s := by
      have hα : 0 ≤ Model.alpha := by norm_num [Model.alpha]
      linarith
    nlinarith only [hs, h76, sq_nonneg (2-s), pow_nonneg hz 3]
  have hneg : (0:ℝ) ≤ 23*Model.alpha := by norm_num [Model.alpha]
  have hmul := mul_le_mul_of_nonneg_left hpoly
    (show 0 ≤ avoidance (n+1) B from measureReal_nonneg)
  have heta := mul_le_mul_of_nonneg_right hav.le hneg
  change _ ≤ avoidance (n+1) B * (3*s^3-19*s^2+52*s-52+76/(n+1:ℝ)) +
    1064*β+204*β at hhigh
  norm_num [Model.eta, Model.alpha] at heta hmul
  linarith only [hhigh, hlow, hmass, hmul, heta, p.beta]

end Height.Work6
