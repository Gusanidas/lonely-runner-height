module

public import Height.Round3
public import Height.Task11.State
public import Height.Task8.Main
public import Height.Removal.Iteration

@[expose] public section

namespace Height.Work11

open MeasureTheory Finset Removal Translation
open scoped Classical
noncomputable section

lemma split_budget {n X d : ℕ} (hr : Room n X d) :
    let P := 25 * Nat.clog 2 n
    0 < P ∧ n^25 ≤ 2^P ∧ X*P^2 ≤ X^3 := by
  let L := Nat.clog 2 n
  change 0 < 25*L ∧ n^25 ≤ 2^(25*L) ∧ X*(25*L)^2 ≤ X^3
  have n2 : 2 ≤ n := (by decide : 2 ≤ 2^32).trans hr.large
  have hl : L ≤ Nat.clog 2 (2*n) := Nat.clog_mono_right 2 (by omega)
  have hP : 25*L ≤ X := by have := hr.length; omega
  refine ⟨Nat.mul_pos (by decide) (Nat.clog_pos (by decide) (by omega : 1 < n)), ?_, ?_⟩
  · rw [Nat.mul_comm 25, pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) n) _
  · exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hP 2)).trans_eq (by ring)

lemma growth_budget {n X d : ℕ} (hr : Room n X d) :
    (2:ℕ)^(X^3) * (1+2*n^26+4*n^51) ≤ 2^(X^6) := by
  have h26 := room_power hr (by decide : 26 ≤ 32)
  have h51 : n^51 ≤ (2^X)^2 := by
    calc
      _ ≤ n^52 := Nat.pow_le_pow_right (room_n_pos hr) (by decide)
      _ = (n^26)^2 := by rw [← pow_mul]
      _ ≤ _ := Nat.pow_le_pow_left h26 _
  have h1 : 1 ≤ (2:ℕ)^X := Nat.one_le_pow _ _ (by decide)
  have hq : (2:ℕ)^X ≤ (2^X)^2 := Nat.le_self_pow (by decide) _
  have hg : 1+2*n^26+4*n^51 ≤ (2:ℕ)^(3*X) := by
    have hh : 1+2*n^26+4*n^51 ≤ 7*(2:ℕ)^(X*2) := by
      rw [pow_mul]
      omega
    refine hh.trans ?_
    rw [show 3*X = X+X*2 by omega, pow_add]
    exact Nat.mul_le_mul_right _ (small_coeff hr)
  have hx : 3 ≤ X^2 := (show 3 ≤ X by have := hr.scale; omega).trans
    (Nat.le_self_pow (by decide) _)
  apply (Nat.mul_le_mul_left _ hg).trans
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have hex : 3*X ≤ X^3 := by
    simpa only [pow_succ X 2] using Nat.mul_le_mul_right X hx
  calc
    _ ≤ 2*X^3 := by omega
    _ ≤ X^3*X^3 := by
      rw [Nat.mul_comm 2]
      exact Nat.mul_le_mul_left _ ((by decide : 2 ≤ 3).trans (hx.trans
        (Nat.pow_le_pow_right (by have := hr.scale; omega) (by decide : 2 ≤ 3))))
    _ = _ := by rw [← pow_add]

private lemma pair_penalty {n p : ℕ} {u δ : ℝ}
    (hpair : (p : ℝ) ≤ δ*(u*((n:ℝ)+1))^2) :
    9/2*(2/(((n+1:ℕ):ℝ)))^2*(p:ℝ) ≤ 18*δ*u^2 := by
  refine (mul_le_mul_of_nonneg_left hpair (by positivity)).trans_eq ?_
  push_cast
  field_simp
  ring

private lemma clipped_integral {d : ℕ} {z : Torus d → ℝ} {good : Set (Torus d)}
    (hzm : Measurable z) (hnneg : ∀ x, 0 ≤ z x) (hgm : MeasurableSet good)
    (hgz : ∀ x ∈ good, z x ≤ 2000) :
    Real.exp (-6000) * volume.real good ≤ ∫ x in good, Real.exp (-3*z x) := by
  have hInt : Integrable (fun x => Real.exp (-3*z x)) (volume : Measure (Torus d)) := by
    apply (integrable_const (1:ℝ)).mono' ((hzm.const_mul _).exp.aestronglyMeasurable)
    filter_upwards with x
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (hnneg x))
  rw [mul_comm, ← smul_eq_mul, ← setIntegral_const]
  apply setIntegral_mono_on (integrable_const _) hInt.integrableOn hgm
  intro x hx
  rw [show (-6000:ℝ) = -3 * 2000 by norm_num]
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hgz x hx) (by norm_num))

private lemma clipped_mass {d : ℕ} {E F : Set (Torus d)} {z : Torus d → ℝ} {f err : ℝ}
    (hm : MeasurableSet (E ∩ {x | z x ≤ 2000})) (hsub : E ⊆ F)
    (htail : volume.real {x ∈ F | 2000 < z x} ≤ err) (hf : volume.real E = f) :
    f-err ≤ volume.real (E ∩ {x | z x ≤ 2000}) := by
  let good := E ∩ {x | z x ≤ 2000}
  have hmiss : E \ good ⊆ {x ∈ F | 2000 < z x} := by
    intro x hx
    exact ⟨hsub hx.1, lt_of_not_ge fun hh => hx.2 ⟨hx.1,hh⟩⟩
  have htail' := (measureReal_mono hmiss).trans htail
  rw [measureReal_sdiff (Set.inter_subset_left : good ⊆ E) hm
    (measure_ne_top volume E), hf] at htail'
  exact sub_le_comm.mp htail'

lemma translation_lower {n M d m : ℕ} (R : Fin m → Row d) (E F : Set (Torus d))
    {u δ f s : ℝ} (hn : 4 ≤ n+1) (hM : 0 < M)
    (hR : ∀ i, 1 < (R i).q ∧ (R i).q ∣ M ∧ reduced (R i) ∧
      (R i).forbid = Model.block (n+1))
    (hpair : (pairs (fun i => (R i).q) : ℝ) ≤ δ*(u*((n:ℝ)+1))^2)
    (hm : MeasurableSet E) (hi : Invariant M E)
    (hsub : E ⊆ F) (htail : volume.real {x ∈ F | 2000 < ∑ i, Z (n+1) M (R i) x} ≤ 2*u^2/1000^2)
    (hf : volume.real E = f) (hs : volume.real (E ∩ formalSet M R) ≤ s) :
    Real.exp (-6000)*(f-2*u^2/1000^2)-18*δ*u^2 ≤ s := by
  let z (x : Torus d) := ∑ i, Z (n+1) M (R i) x
  let good := E ∩ {x | z x ≤ 2000}
  have hz (i) := Work8.result.2 (R i) hn hM (hR i).2.1
  have hzm : Measurable z := Finset.measurable_sum _ fun i _ => (hz i).1
  have hgm : MeasurableSet good := hm.inter (measurableSet_le hzm measurable_const)
  have hgi : Invariant M good := by
    intro x y hy
    have hz' : z (x+y) = z x := sum_congr rfl fun i _ => (hz i).2.2.1 x y hy
    change (x+y ∈ E ∧ z (x+y) ≤ 2000) ↔ (x ∈ E ∧ z x ≤ 2000)
    rw [hz', hi x y hy]
  have hmass : f-2*u^2/1000^2 ≤ volume.real good := clipped_mass hgm hsub htail hf
  have hcorr := pair_penalty hpair
  have he := Work8.result.1 R good hn hM hR hgm hgi
  have hnneg (x : Torus d) : 0 ≤ z x := sum_nonneg fun i _ => ((hz i).2.1 x).1
  have hI := clipped_integral hzm hnneg hgm (fun _ hx => hx.2)
  have hsub' : good ∩ formalSet M R ⊆ E ∩ formalSet M R :=
    fun _ hx => ⟨hx.1.1,hx.2⟩
  have hs' : volume.real (good ∩ formalSet M R) ≤ s :=
    (measureReal_mono hsub' (measure_ne_top volume _)).trans hs
  exact ((sub_le_sub
    ((mul_le_mul_of_nonneg_left hmass (Real.exp_pos _).le).trans hI) hcorr).trans he).trans hs'

theorem update_result (split : SplitGoal) (temporary : TemporaryGoal) : UpdateGoal := by
  intro n X h k V A s hr hv hc hA hexp hAn hAX hk hkn hdef hcost hclean
  let B := candidates s h
  let u := fraction n k
  let δ : ℝ := 1/(1000000*A)
  let Q := n^25
  let W := 2^h*Q
  let Pbits := 25*Nat.clog 2 n
  have hBW : B ⊆ V \ s.B := candidate_subset s h
  have hBk : B.card ≤ k := (card_le_card hBW).trans hdef
  have hBpos : Positive B := fun v hv' => hv.1 v (mem_sdiff.mp (hBW hv')).1
  have hu : (1/((n:ℝ)+1)) ≤ u := by
    have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
    exact div_le_div_of_nonneg_right hk' (by positivity)
  have hun : u*((n:ℝ)+1) = k := by unfold u fraction; field_simp
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hXδ : 1 ≤ δ * X := by
    dsimp [δ]
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)]
    simpa only [one_mul] using hAX
  obtain ⟨hPb,hQ,hPX⟩ := split_budget hr
  obtain ⟨R,hR⟩ := representable_rows (h := h) s hv
  let M := Work2.period R
  have hM : 0 < M := Work2.period_pos R
  have hRq (i : Fin B.card) :
      (R i).q ∣ M ∧ (R i).q ≤ Q ∧ size (R i).a ≤ W ∧
      ((R i).q:ℤ) * ((s.L:ℤ) * (((speedIndex B) i).val:ℤ)) = dot (R i).a s.b ∧
      (R i).forbid = Model.block (n+1) :=
    ⟨Work2.divides_period R i, (hR i).1, (hR i).2.1, (hR i).2.2.2⟩
  have hupper := joint_formal_bound s R hr hv hc hkn hdef hcost hclean hM
    (fun i => ⟨(hRq i).1,(hR i).1,(hR i).2⟩)
  obtain ⟨D,F,a,m,U,hD,hdiv,hDb,hFB,hFrows,hm,hU,hpairs,hsplit⟩ :=
    split s.b (speedIndex B) R hM s.pos hBpos hBk hk hPb hQ hδ hXδ hRq
  let M' := M/D
  have hM' : 0 < M' := Nat.div_pos (Nat.le_of_dvd hM hdiv) hD
  have n3 : 3 ≤ n := (by decide : 3 ≤ 2^32).trans hr.large
  have hmR : (m:ℝ) ≤ u*((n:ℝ)+1) := by
    rw [hun]
    exact_mod_cast hm
  obtain ⟨P,hPw,hPc,hPt⟩ :=
    temporary U u n3 hM' ((by positivity : 0 ≤ 1/((n:ℝ)+1)).trans hu) hmR
      (fun i => ⟨(hU i).1,(hU i).2.1,(hU i).2.2.1,(hU i).2.2.2.1,(hU i).2.2.2.2⟩)
  have hF := hFB.trans hBW
  have he (i : ↥F) : a i ≠ 0 ∧ ((D*s.L:ℕ):ℤ) * (i.val:ℤ) = dot (a i) s.b :=
    ⟨(hFrows i).1,(hFrows i).2.2⟩
  let t := gainState s D hD a hF he P
  have hinc : s.B ⊆ t.B := subset_union_left
  have htcost : t.cost ≤ 2^(h+X^6) := by
    have hFn : F.card ≤ n := (card_le_card hFB).trans (hBk.trans hkn)
    have hsum : (∑ i : ↥F, 2*size (a i)) ≤ 2*n*(D*W) := calc
      _ ≤ ∑ _i : ↥F, 2*(D*W) := sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hFrows i).2.1
      _ = F.card*(2*(D*W)) := by simp
      _ ≤ n*(2*(D*W)) := Nat.mul_le_mul_right _ hFn
      _ = _ := by ring
    have hc' : P.cost ≤ 4*n*Q*(D*W) := hPc.trans (by gcongr; exact hm.trans hkn)
    have hD' : D ≤ 2^(X^3) := hDb.trans (Nat.pow_le_pow_right (by decide) hPX)
    calc
      _ ≤ D*s.cost + (∑ i : ↥F, 2*size (a i)) + P.cost := gain_cost s D hD a hF he P
      _ ≤ D*2^h + 2*n*(D*W) + 4*n*Q*(D*W) := by gcongr
      _ = 2^h*(D*(1+2*n^26+4*n^51)) := by
        dsimp [W,Q]
        rw [pow_succ n 25, show n^51 = n^25*n^25*n by ring]
        ring
      _ ≤ _ := by
        rw [pow_add]
        exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_right _ hD').trans (growth_budget hr))
  have htw : t.aux.width ≤ s.aux.width + 2*u/1000 := by
    change (updateMasks D hD s.aux P).width ≤ _
    rw [updateMasks_width]
    linarith only [hPw]
  refine ⟨t,rfl,hinc,htcost,htw,fun hclean' => ?_⟩
  let E := (fun x : Torus s.d => M' • x) ⁻¹' t.event
  have hEm : MeasurableSet E := (event_meas t).preimage (torus_dilation M' hM').measurable
  have hEi : Invariant M' E := by
    intro x y hy
    change M' • (x+y) ∈ t.event ↔ M' • x ∈ t.event
    rw [smul_add, hy, add_zero]
  have hEg :
      E = ((fun x : Torus s.d => M • x) ⁻¹' s.event ∩
        (fun x : Torus s.d => M' • x) ⁻¹' ordinary n a) ∩ formalSet M' P.rows :=
    gain_event s D hD hdiv a hF he P
  have hEf : volume.real E = t.formal :=
    (torus_dilation M' hM').measureReal_preimage (event_meas t).nullMeasurableSet
  let joint := formalSet M (Fin.append (integralRows s) R)
  have hsubset : E ∩ formalSet M' U ⊆ joint := by
    change E ∩ formalSet M' U ⊆ formalSet M (Fin.append (integralRows s) R)
    rw [hEg, formal_append, formal_integral _ (integralRows_q s), event_rows, hsplit]
    rintro x ⟨⟨⟨hOld,hFixed⟩,_⟩,hMoving⟩
    exact ⟨hOld,hFixed,hMoving⟩
  have hpair' : (pairs (fun i => (U i).q) : ℝ) ≤ δ*(u*((n:ℝ)+1))^2 := by rwa [hun]
  have hlower := translation_lower U E (formalSet M' P.rows) (by omega) hM'
    (fun i => ⟨(hU i).1, (hU i).2.1, (hU i).2.2.2.1, (hU i).2.2.2.2.2⟩)
    hpair' hEm hEi (by rw [hEg]; exact Set.inter_subset_right) hPt hEf
    (measureReal_mono hsubset (measure_ne_top volume _))
  have hclose := close_result t hr htcost hclean'
  exact Halving.recurrence hA hAn hu rfl hexp measureReal_nonneg hlower hupper
    ((sub_le_iff_le_add.mp (abs_sub_le_iff.mp hclose).1).trans_eq (add_comm _ _))

theorem result : Height.Task11 := ⟨close_result, update_result⟩

end
end Height.Work11
