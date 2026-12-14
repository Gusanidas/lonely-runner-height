module

public import Height.Task6.Compare

/-! Transfer of one to three retained events from the formal product torus. -/
@[expose] public section
noncomputable section
namespace Height.Work6

open MeasureTheory Finset
open scoped Classical
local notation "𝕋" => UnitAddCircle

def avoiding (N : ℕ) (B : Speeds) : Set 𝕋 := {t | ∀ v ∈ B, t ∉ blocked N v}

def simultaneous (n : ℕ) (U I : Speeds) : Set 𝕋 := ⋂ v : ↥I, retained n U v

theorem measurable_avoiding (N : ℕ) (B : Speeds) : MeasurableSet (avoiding N B) := by
  have h : avoiding N B = ⋂ v : ↥B, (blocked N v)ᶜ := by ext; simp [avoiding]
  rw [h]
  exact MeasurableSet.iInter fun _ => (measurable_blocked _ _).compl

theorem measurable_simultaneous (n : ℕ) (U I : Speeds) :
    MeasurableSet (simultaneous n U I) :=
  MeasurableSet.iInter fun _ => measurable_retained _ _ _

theorem avoiding_mass (N : ℕ) (B : Speeds) :
    volume.real (avoiding N B) = avoidance N B := by
  congr 1
  ext t
  simp [avoiding, blocked, radius]

def rowEvent {ι : Type*} {d : ℕ} (M : ℕ) (R : ι → Row d) : Set (Torus d) :=
  {z | ∀ j, phase M (R j) z ∉ (R j).forbid}

theorem rowEvent_measurable {ι : Type*} [Countable ι] {d : ℕ}
    (M : ℕ) (R : ι → Row d) : MeasurableSet (rowEvent M R) := by
  have he : rowEvent M R = ⋂ j, (phase M (R j)) ⁻¹' ((R j).forbid)ᶜ := by
    ext; simp [rowEvent]
  rw [he]
  exact MeasurableSet.iInter fun j =>
    (R j).measurable.compl.preimage (Work2.phase_cont _ _).measurable

theorem compare_rows {ι : Type*} [Fintype ι] {n X J x d M : ℕ} {β : ℝ}
    (p : Model.Params n X J β) (hx : X ≤ x) (hd : 1 ≤ d) (hdx : d ≤ x)
    (hM : 0 < M) (b : Vec d) (R : ι → Row d) (hr : Fintype.card ι ≤ 5*n)
    (hq : ∀ j, (R j).q ∣ M ∧ (R j).q ≤ 2^x)
    (hs : ∀ j, size (R j).a ≤ 2^x ∧ (R j).ends.card ≤ 4)
    (hf : FreeTo b (2^(x^114))) :
    |volume.real (orbit b ⁻¹' rowEvent M R) - volume.real (rowEvent M R)| ≤ (n:ℝ)⁻¹^12 := by
  let e := (Fintype.equivFin ι).symm
  let S : Fin (Fintype.card ι) → Row d := R ∘ e
  have hn : 1 ≤ n := (by decide : 1 ≤ 2^32).trans p.large
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hx' : 2^32 ≤ x := p.scale.trans hx
  have hlen : (2*n)^32 ≤ 2^x := p.length.trans (Nat.pow_le_pow_right (by decide) hx)
  have hcost : cost S ≤ 1+20*n*2^x := by
    unfold cost
    apply Nat.add_le_add_left
    calc
      _ ≤ ∑ _j : Fin (Fintype.card ι), 4*2^x := by
        exact sum_le_sum fun j _ => Nat.mul_le_mul (hs (e j)).2 (hs (e j)).1
      _ = Fintype.card ι * (4*2^x) := by simp
      _ ≤ (5*n) * (4*2^x) := Nat.mul_le_mul_right _ hr
      _ = _ := by ring
  have hcount : (univ.filter fun j => (S j).q ≠ 1).card ≤ 5*n :=
    (card_filter_le _ _).trans (by simpa using hr)
  have hμ : (1:ℝ) ≤ (n:ℝ)⁻¹^12 * ((2^x : ℕ) : ℝ) := by
    rw [inv_pow, ← div_eq_inv_mul, one_le_div (by positivity)]
    exact_mod_cast (calc
      n^12 ≤ (2*n)^12 := Nat.pow_le_pow_left (by omega) _
      _ ≤ (2*n)^32 := Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ _ := hlen)
  push_cast at hμ
  have h := Height.comparison (Q := 2^x) b S ((n:ℝ)⁻¹^12) hn hd
    (Nat.one_le_pow _ _ (by decide)) hM hx' hdx hlen
    (le_refl _) (by positivity) (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hn'))
    hμ (fun j => hq (e j)) hcount
    (fun a ha => hf a (ha.trans (comparison_budget p hx hd hdx S hcost)))
  have he : formalSet M S = rowEvent M R := by
    ext z
    change (∀ j, phase M (R (e j)) z ∉ (R (e j)).forbid) ↔
      ∀ i, phase M (R i) z ∉ (R i).forbid
    constructor
    · intro h i
      obtain ⟨j, rfl⟩ := e.surjective i
      exact h j
    · exact fun h j => h (e j)
  simpa [close, actualSet, he] using h

theorem phase_orbit {d M q v : ℕ} {b : Vec d} {R : Row d} (hq : R.q = q)
    (hM : q ∣ M) (hv : dot R.a b = (q:ℤ)*v) (t : 𝕋) :
    phase M R (orbit b t) = v • (M • t) := by
  rw [phase, Work2.pairing, hq, hv]
  suffices he : ((M / q : ℕ) : ℤ) • (((q:ℤ)*(v:ℤ)) • t) =
      (v:ℤ) • ((M:ℤ) • t) by
    simpa only [natCast_zsmul] using he
  have h : (↑(M / q) : ℤ) * ((q:ℤ)*v) = (v:ℤ) * M := by
    rw [← mul_assoc, ← Nat.cast_mul, Nat.div_mul_cancel hM, mul_comm]
  rw [← mul_smul, ← mul_smul, h]

def extendRow {d : ℕ} (k : ℕ) (r : Row d) : Row (d+k) where
  a := Fin.append r.a 0
  nz := by
    intro h
    exact r.nz (funext fun i => by simpa using congrFun h (Fin.castAdd k i))
  q := r.q
  pos := r.pos
  forbid := r.forbid
  measurable := r.measurable
  ends := r.ends
  boundary := r.boundary

theorem extendRow_size {d k : ℕ} (r : Row d) :
    size (extendRow k r).a ≤ size r.a := by
  apply Work2.size_le.mpr
  intro j
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective j
  cases i with
  | inl i => simpa [extendRow] using Work2.size_le.mp (le_refl (size r.a)) i
  | inr i => simp [extendRow]

theorem phase_extendRow {d k : ℕ} (M : ℕ) (r : Row d) (z : Torus (d+k)) :
    phase M (extendRow k r) z = phase M r (fun j => z (Fin.castAdd k j)) := by
  simp [phase, extendRow, Fin.sum_univ_add]

def unitVec {d : ℕ} (j : Fin d) : Vec d := fun i => if i = j then 1 else 0

theorem unitVec_ne_zero {d : ℕ} (j : Fin d) : unitVec j ≠ 0 := by
  intro h
  have := congrFun h j
  simp [unitVec] at this

theorem unitVec_size {d : ℕ} (j : Fin d) : size (unitVec j) ≤ 1 :=
  Work2.size_le.mpr fun i => by by_cases h : i = j <;> simp [unitVec, h]

def outsideRow {d : ℕ} (j : Fin d) (q : ℕ) (hq : 0 < q) (r : ℝ) (flag : Bool) :
    Row d :=
  arcRow (unitVec j) (unitVec_ne_zero j) q hq r flag

theorem phase_outsideRow {d : ℕ} (j : Fin d) (q : ℕ) (hq : 0 < q) (r : ℝ)
    (flag : Bool) (M : ℕ) (z : Torus d) :
    phase M (outsideRow j q hq r flag) z = (M/q) • z j := by
  classical
  simp [phase, outsideRow, arcRow, unitVec, ite_smul]

def outsideEvent (n M : ℕ) (U : Speeds) (v : ℕ) : Set 𝕋 :=
  {y | ‖M • y‖ ≤ radius (n+1) ∧
    ∀ u ∈ earlier n U v,
      radius (n+1) / deletionDivisor u v < ‖(M/deletionDivisor u v) • y‖}

theorem outside_meas (n M : ℕ) (U : Speeds) (v : ℕ) :
    MeasurableSet (outsideEvent n M U v) := by
  have h : outsideEvent n M U v =
      {y | ‖M • y‖ ≤ radius (n+1)} ∩
        ⋂ u : ↥(earlier n U v), {y |
          radius (n+1) / deletionDivisor u v < ‖(M/deletionDivisor u v) • y‖} := by
    ext; simp [outsideEvent]
  rw [h]
  exact (isClosed_le (by fun_prop) continuous_const).measurableSet.inter
    (MeasurableSet.iInter fun _ => (isOpen_lt continuous_const (by fun_prop)).measurableSet)

theorem mem_outside_orbit {n M v : ℕ} {U : Speeds} (hvM : v ∣ M) (t : 𝕋) :
    v • t ∈ outsideEvent n M U v ↔ M • t ∈ retained n U v := by
  rw [mem_retained]
  change (‖M • (v • t)‖ ≤ radius (n+1) ∧ _) ↔
    (‖v • (M • t)‖ ≤ radius (n+1) ∧ _)
  rw [smul_comm M v]
  apply and_congr_right'
  refine forall_congr' fun u => forall_congr' fun _ => ?_
  have hd : deletionDivisor u v ∣ v := ⟨u.gcd v, by rw [Nat.mul_comm, gcd_mul_deletionDivisor]⟩
  have he : (M / deletionDivisor u v) * v = u.gcd v * M := by
    calc
      _ = (M / deletionDivisor u v) * (u.gcd v * deletionDivisor u v) :=
        congrArg ((M / deletionDivisor u v) * ·) (gcd_mul_deletionDivisor u v).symm
      _ = _ := by rw [← mul_left_comm, Nat.div_mul_cancel (hd.trans hvM)]
  change (radius (n+1) / deletionDivisor u v < ‖(M / deletionDivisor u v) • (v • t)‖) ↔
    ¬ ‖u.gcd v • (M • t)‖ ≤ radius (n+1) / deletionDivisor u v
  rw [← mul_smul, ← mul_smul, he, not_le]

theorem outside_mass {n M v : ℕ} {U : Speeds} (hv : 0 < v) (hM : 0 < M) (hvM : v ∣ M) :
    volume.real (outsideEvent n M U v) = volume.real (retained n U v) := by
  have he : (fun t : 𝕋 => (v:ℤ) • t) ⁻¹' outsideEvent n M U v =
      (fun t : 𝕋 => (M:ℤ) • t) ⁻¹' retained n U v := by
    ext t
    simpa only [Set.mem_preimage, natCast_zsmul] using mem_outside_orbit (n := n) (U := U) hvM t
  have hv' := Measure.measurePreserving_zsmul (volume : Measure 𝕋)
    (by exact_mod_cast hv.ne' : (v:ℤ) ≠ 0)
  have hM' := Measure.measurePreserving_zsmul (volume : Measure 𝕋)
    (by exact_mod_cast hM.ne' : (M:ℤ) ≠ 0)
  rw [← hv'.measureReal_preimage (outside_meas _ _ _ _).nullMeasurableSet,
    he, hM'.measureReal_preimage (measurable_retained _ _ _).nullMeasurableSet]

/-- A dummy test of radius -1 allows one uniform index type for the rows. -/
def extraRow {d : ℕ} (n : ℕ) (U : Speeds) {v : ℕ} (hv : 0 < v)
    (j : Fin d) (u : Option ↥U) : Row d :=
  match u with
  | none => outsideRow j 1 (by decide) (radius (n+1)) true
  | some u =>
    if (u : ℕ) ∈ earlier n U v then
      outsideRow j (deletionDivisor u v) (deletionDivisor_pos hv)
        (radius (n+1) / deletionDivisor u v) false
    else outsideRow j 1 (by decide) (-1) false

theorem extraRow_bounds {d n x M : ℕ} {U : Speeds} {v : ℕ} (hv : 0 < v)
    (hvM : v ∣ M) (hn : n^2 ≤ 2^x) (j : Fin d) (u : Option ↥U) :
    ((extraRow n U hv j u).q ∣ M ∧ (extraRow n U hv j u).q ≤ 2^x) ∧
      (size (extraRow n U hv j u).a ≤ 2^x ∧ (extraRow n U hv j u).ends.card ≤ 2) := by
  have h1 : 1 ≤ 2^x := Nat.one_le_pow _ _ (by decide)
  cases u with
  | none =>
    exact ⟨⟨one_dvd _, h1⟩, (unitVec_size j).trans h1, arcRow_ends _ _ _ _⟩
  | some u =>
    by_cases hu : (u : ℕ) ∈ earlier n U v
    · simp only [extraRow, ite_eq_left hu]
      have hd : deletionDivisor u v ∣ v :=
        ⟨u.val.gcd v, by rw [Nat.mul_comm, gcd_mul_deletionDivisor]⟩
      exact ⟨⟨hd.trans hvM, (mem_filter.mp hu).2.2.trans hn⟩,
        (unitVec_size j).trans h1, arcRow_ends _ _ _ _⟩
    · simp only [extraRow, ite_eq_right hu]
      exact ⟨⟨one_dvd _, h1⟩, (unitVec_size j).trans h1, arcRow_ends _ _ _ _⟩

theorem extraRow_event {d n M v : ℕ} {U : Speeds} (hv : 0 < v)
    (j : Fin d) (z : Torus d) :
    (∀ u : Option ↥U, phase M (extraRow n U hv j u) z ∉ (extraRow n U hv j u).forbid) ↔
      z j ∈ outsideEvent n M U v := by
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · have h0 := h none
      simpa [extraRow, outsideRow, arcRow, phase, unitVec, ite_smul] using h0
    · intro u hu
      have hh := h (some ⟨u, (mem_filter.mp hu).1⟩)
      simp only [extraRow, ite_eq_left hu, phase_outsideRow] at hh
      exact lt_of_not_ge hh
  · rintro ⟨hz, hf⟩ (_ | u)
    · simpa [extraRow, outsideRow, arcRow, phase, unitVec, ite_smul] using hz
    · by_cases hu : (u : ℕ) ∈ earlier n U v
      · simp only [extraRow, ite_eq_left hu, phase_outsideRow]
        exact not_le.mpr (hf u hu)
      · simp only [extraRow, ite_eq_right hu, phase_outsideRow]
        exact not_le.mpr ((by norm_num : (-1:ℝ) < 0).trans_le (norm_nonneg _))

theorem split_torus_preserving (d k : ℕ) :
    MeasurePreserving
      (fun z : Torus (d+k) => ((fun j : Fin d => z (Fin.castAdd k j)),
        (fun j : Fin k => z (Fin.natAdd d j)))) volume volume := by
  let e := @finSumFinEquiv d k
  have h := (volume_measurePreserving_sumPiEquivProdPi
    (fun _ : Fin d ⊕ Fin k => 𝕋)).comp
      (volume_measurePreserving_piCongrLeft (fun _ : Fin d ⊕ Fin k => 𝕋) e.symm)
  convert h using 1
  ext z j
  · simp only [Function.comp_apply, MeasurableEquiv.coe_sumPiEquivProdPi,
      MeasurableEquiv.coe_piCongrLeft, Equiv.sumPiEquivProdPi, Equiv.coe_fn_mk]
    simpa only [Equiv.symm_apply_apply, e, finSumFinEquiv_apply_left, finSumFinEquiv_symm_apply_castAdd] using
      (Equiv.piCongrLeft_apply_apply (fun _ : Fin d ⊕ Fin k => 𝕋) e.symm z
        (e (Sum.inl j))).symm
  · simp only [Function.comp_apply, MeasurableEquiv.coe_sumPiEquivProdPi,
      MeasurableEquiv.coe_piCongrLeft, Equiv.sumPiEquivProdPi, Equiv.coe_fn_mk]
    simpa only [Equiv.symm_apply_apply, e, finSumFinEquiv_apply_right, finSumFinEquiv_symm_apply_natAdd] using
      (Equiv.piCongrLeft_apply_apply (fun _ : Fin d ⊕ Fin k => 𝕋) e.symm z
        (e (Sum.inr j))).symm

theorem rowEvent_prod_mass {d k : ℕ} {S : Set (Torus d)} {E : Fin k → Set 𝕋}
    (hS : MeasurableSet S) (hE : ∀ j, MeasurableSet (E j)) :
    volume.real {z : Torus (d+k) | (fun j => z (Fin.castAdd k j)) ∈ S ∧
      ∀ j, z (Fin.natAdd d j) ∈ E j} =
      volume.real S * ∏ j, volume.real (E j) := by
  let T : Set (Torus k) := Set.univ.pi E
  have hT : MeasurableSet T := MeasurableSet.univ_pi hE
  have hTS : {z : Torus (d+k) | (fun j => z (Fin.castAdd k j)) ∈ S ∧
      ∀ j, z (Fin.natAdd d j) ∈ E j} =
      (fun z : Torus (d+k) => ((fun j : Fin d => z (Fin.castAdd k j)),
        (fun j : Fin k => z (Fin.natAdd d j)))) ⁻¹' (S ×ˢ T) := by
    ext; simp [T, Set.mem_pi]
  rw [hTS, (split_torus_preserving d k).measureReal_preimage (hS.prod hT).nullMeasurableSet]
  change ((volume : Measure (Torus d)).prod volume).real (S ×ˢ T) = _
  rw [measureReal_prod_prod]
  congr 1
  rw [measureReal_def]
  simp [T, volume_pi_pi, ENNReal.toReal_prod, measureReal_def]

theorem represents_rows {d x N : ℕ} {b : Vec d} {B : Speeds}
    (hB : Positive B) (h : Model.Represents B b x) :
    ∃ R : ↥B → Row d, ∀ i,
      (R i).q ≤ 2^x ∧ size (R i).a ≤ 2^x ∧ (R i).ends.card ≤ 2 ∧
      dot (R i).a b = ((R i).q : ℤ)*(i.val:ℤ) ∧
      (R i).forbid = {t | ‖t‖ ≤ radius N} := by
  have hex (i : ↥B) := h.2 i i.property
  choose a q hq hq' ha he using hex
  have hqpos (i : ↥B) : 0 < q i := by have := hq i; omega
  have hnz (i : ↥B) : a i ≠ 0 := by
    intro hz
    have hi := he i
    rw [hz] at hi
    have hp : (0:ℤ) < (q i : ℤ) * (i.val : ℤ) := mul_pos
      (by exact_mod_cast hqpos i) (by exact_mod_cast hB i i.property)
    have hz' : dot (0 : Vec d) b = 0 := by simp [dot]
    exact hp.ne' (hi.trans hz')
  exact ⟨fun i => arcRow (a i) (hnz i) (q i) (hqpos i) (radius N) false,
    fun i => ⟨hq' i, ha i, arcRow_ends _ _ _ _, (he i).symm, rfl⟩⟩

theorem transfer {n X J x d : ℕ} {β : ℝ} {V B U I : Speeds} (b : Vec d)
    (p : Model.Params n X J β) (hV : Valid (n+1) V) (hBV : B ⊆ V) (hUV : U ⊆ V)
    (hIU : I ⊆ U) (hI : 1 ≤ I.card) (hI3 : I.card ≤ 3)
    (hrep : Model.Represents B b x) (hd : d ≤ Model.dim β J) (hx : X ≤ x)
    (hf : FreeTo b (2^(x^114))) (hex : ¬ Model.Exceptional b x I) :
    |volume.real (avoiding (n+1) B ∩ simultaneous n U I) -
      avoidance (n+1) B * ∏ v ∈ I, volume.real (retained n U v)| ≤
      β * (2 / ((n+1 : ℕ) : ℝ))^I.card := by
  have hBN : B.card ≤ n := (card_le_card hBV).trans (by have := hV.2; omega)
  have hUN : U.card ≤ n := (card_le_card hUV).trans (by have := hV.2; omega)
  have hv (v : ↥I) : 0 < v.val := hV.1 v (hUV (hIU v.property))
  have hn : 3 ≤ n := (by decide : 3 ≤ 2^32).trans p.large
  obtain ⟨R, hR⟩ := represents_rows (N := n+1) (fun v hv => hV.1 v (hBV hv)) hrep
  let M := (univ.lcm fun i : ↥B => (R i).q) * ∏ i : ↥I, i.val
  have hM : 0 < M := mul_pos
    (by
      rw [Nat.pos_iff_ne_zero, ne_eq, Finset.lcm_eq_zero_iff]
      exact fun ⟨i, _, h⟩ => (R i).pos.ne' h)
    (prod_pos fun i _ => hv i)
  have hqM (i : ↥B) : (R i).q ∣ M :=
    (dvd_lcm (f := fun i : ↥B => (R i).q) (mem_univ i)).trans (dvd_mul_right ..)
  have hvM (i : ↥I) : i.val ∣ M :=
    (dvd_prod_of_mem (fun i : ↥I => i.val) (mem_univ i)).trans (dvd_mul_left ..)
  let e : Fin I.card ≃ ↥I := (Fintype.equivFinOfCardEq (Fintype.card_coe I)).symm
  let b' := Fin.append b (fun j : Fin I.card => ((e j).val : ℤ))
  let RR : ↥B ⊕ (Fin I.card × Option ↥U) → Row (d+I.card) :=
    Sum.elim (fun i => extendRow I.card (R i))
      (fun ju => extraRow n U (hv (e ju.1)) (Fin.natAdd d ju.1) ju.2)
  have hRRcard : Fintype.card (↥B ⊕ (Fin I.card × Option ↥U)) ≤ 5*n := by
    simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_option]
    calc
      _ ≤ n+3*(n+1) := by gcongr
      _ ≤ _ := by omega
  have hnsq : n^2 ≤ 2^x := calc
    _ ≤ (2*n)^2 := Nat.pow_le_pow_left (by omega) _
    _ ≤ (2*n)^32 := Nat.pow_le_pow_right (by omega) (by decide)
    _ ≤ _ := p.length.trans (Nat.pow_le_pow_right (by decide) hx)
  have hRRq (j) : (RR j).q ∣ M ∧ (RR j).q ≤ 2^x := by
    cases j with
    | inl i => exact ⟨hqM i, (hR i).1⟩
    | inr ju => exact (extraRow_bounds (hv (e ju.1)) (hvM (e ju.1)) hnsq _ _).1
  have hRRs (j) : size (RR j).a ≤ 2^x ∧ (RR j).ends.card ≤ 2 := by
    cases j with
    | inl i => exact ⟨(extendRow_size _).trans (hR i).2.1, (hR i).2.2.1⟩
    | inr ju => exact (extraRow_bounds (hv (e ju.1)) (hvM (e ju.1)) hnsq _ _).2
  have hdx : d + I.card ≤ x := by have := p.room; omega
  have hclose := compare_rows p hx (by omega : 1 ≤ d+I.card) hdx hM b' RR
    hRRcard hRRq (fun j => ⟨(hRRs j).1, (hRRs j).2.trans (by decide)⟩) (append_free hf hex e)
  have heOld : orbit b ⁻¹' rowEvent M R =
      (fun t : 𝕋 => M • t) ⁻¹' avoiding (n+1) B := by
    ext t
    change (∀ i : ↥B, phase M (R i) (orbit b t) ∉ (R i).forbid) ↔
      ∀ v ∈ B, M • t ∉ blocked (n+1) v
    simp only [fun i => phase_orbit rfl (hqM i) (hR i).2.2.2.1 t,
      fun i => (hR i).2.2.2.2, blocked]
    exact Subtype.forall
  have heJoint : rowEvent M RR = {z : Torus (d+I.card) |
      (fun j => z (Fin.castAdd I.card j)) ∈ rowEvent M R ∧
      ∀ j, z (Fin.natAdd d j) ∈ outsideEvent n M U (e j).val} := by
    ext z
    change (∀ j, phase M (RR j) z ∉ (RR j).forbid) ↔ _
    rw [Sum.forall]
    apply and_congr
    · change (∀ i : ↥B, phase M (extendRow I.card (R i)) z ∉ (R i).forbid) ↔
        ∀ i : ↥B, phase M (R i) (fun j => z (Fin.castAdd I.card j)) ∉ (R i).forbid
      simp only [phase_extendRow]
    · rw [Prod.forall]
      exact forall_congr' fun j => by
        simpa only [RR, Sum.elim_inr] using
          extraRow_event (n := n) (M := M) (U := U) (hv (e j)) (Fin.natAdd d j) z
  have hact :
      orbit b' ⁻¹' rowEvent M RR =
        (fun t : 𝕋 => M • t) ⁻¹' (avoiding (n+1) B ∩ simultaneous n U I) := by
    ext t
    rw [heJoint]
    change ((fun j => orbit b' t (Fin.castAdd I.card j)) ∈ rowEvent M R ∧
      ∀ j, orbit b' t (Fin.natAdd d j) ∈ outsideEvent n M U (e j).val) ↔
      M • t ∈ avoiding (n+1) B ∩ simultaneous n U I
    simp only [b', orbit, Fin.append_left, Fin.append_right, natCast_zsmul, Set.mem_inter_iff]
    apply and_congr
    · exact Set.ext_iff.mp heOld t
    · simp only [simultaneous, Set.mem_iInter]
      refine (forall_congr' fun j => mem_outside_orbit (n := n) (U := U) (hvM (e j)) t).trans ?_
      constructor
      · intro h i
        obtain ⟨j, rfl⟩ := e.surjective i
        exact h j
      · exact fun h j => h (e j)
  have hMpres : MeasurePreserving (fun t : 𝕋 => M • t) volume volume := by
    simpa only [natCast_zsmul] using Measure.measurePreserving_zsmul (volume : Measure 𝕋)
      (by exact_mod_cast hM.ne' : (M:ℤ) ≠ 0)
  rw [hact, hMpres.measureReal_preimage ((measurable_avoiding _ _).inter
    (measurable_simultaneous _ _ _)).nullMeasurableSet, heJoint,
    rowEvent_prod_mass (rowEvent_measurable M R) (fun _ => outside_meas _ _ _ _)] at hclose
  have hprod : (∏ j, volume.real (outsideEvent n M U (e j).val)) =
      ∏ v ∈ I, volume.real (retained n U v) := by
    rw [← prod_coe_sort I]
    exact Fintype.prod_equiv e _ _ fun j => outside_mass (hv (e j)) hM (hvM (e j))
  rw [hprod] at hclose
  have hbase : |avoidance (n+1) B - volume.real (rowEvent M R)| ≤ (n:ℝ)⁻¹^12 := by
    by_cases hdn : d = 0
    · have hB0 : IsEmpty ↥B := ⟨fun i => by
        have he := (hR i).2.2.2.1
        have hp : (0:ℤ) < ((R i).q:ℤ) * (i.val:ℤ) := mul_pos
          (by exact_mod_cast (R i).pos) (by exact_mod_cast hV.1 i (hBV i.property))
        have hz : dot (R i).a b = 0 := by subst d; simp [dot]
        omega⟩
      have hBempty : B = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        exact fun v hv => hB0.false ⟨v, hv⟩
      have hRow : rowEvent M R = Set.univ := by ext; simp [rowEvent]
      rw [hRow, ← avoiding_mass]
      have he : avoiding (n+1) B = Set.univ := by simp [avoiding, hBempty]
      have huv : (volume : Measure (Torus d)) Set.univ = 1 := by
        have heq : (Set.univ : Set (Torus d)) = Set.univ.pi (fun _ => Set.univ) := by simp
        rw [heq, volume_pi_pi]
        simp
      simp [he, measureReal_def, huv]
    · have hc := compare_rows p hx (by omega : 1 ≤ d) (by omega : d ≤ x) hM b R
        (by rw [Fintype.card_coe]; omega) (fun i => ⟨hqM i, (hR i).1⟩)
        (fun i => ⟨(hR i).2.1, (hR i).2.2.1.trans (by decide)⟩) hf
      rwa [heOld, hMpres.measureReal_preimage (measurable_avoiding _ _).nullMeasurableSet,
        avoiding_mass] at hc
  let product := ∏ v ∈ I, volume.real (retained n U v)
  have hp0 : 0 ≤ product := prod_nonneg fun _ _ => measureReal_nonneg
  have hp1 : product ≤ 1 := by
    have hpw (v : ℕ) (hvI : v ∈ I) :=
      retained_mass_le (U := U) (by omega : 1 ≤ n) (hv ⟨v, hvI⟩)
    have hn' : (2:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast (show 2 ≤ n+1 by omega)
    calc
      _ ≤ ∏ _v ∈ I, (1 : ℝ) := prod_le_prod₀ (fun _ _ => measureReal_nonneg) fun v hvI =>
        (hpw v hvI).trans ((div_le_one (by positivity)).mpr hn')
      _ = 1 := by simp
  change |volume.real _ - avoidance (n+1) B * product| ≤ _
  calc
    _ ≤ |volume.real (avoiding (n+1) B ∩ simultaneous n U I) -
        volume.real (rowEvent M R) * product| +
          |(volume.real (rowEvent M R)-avoidance (n+1) B) * product| := by
        convert abs_add_le
          (volume.real (avoiding (n+1) B ∩ simultaneous n U I) -
            volume.real (rowEvent M R) * product)
          ((volume.real (rowEvent M R)-avoidance (n+1) B) * product) using 2; ring
    _ ≤ (n:ℝ)⁻¹^12 + (n:ℝ)⁻¹^12 := by
      apply add_le_add hclose
      rw [abs_mul, abs_of_nonneg hp0, abs_sub_comm]
      exact (mul_le_mul_of_nonneg_right hbase hp0).trans (mul_le_of_le_one_right (by positivity) hp1)
    _ = 2 * (n:ℝ)⁻¹^12 := by ring
    _ ≤ _ := comparison_error p hI3

end Height.Work6
