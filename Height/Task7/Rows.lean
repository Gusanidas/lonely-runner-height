module

public import Height.Task7.Representation

public section
namespace Height.Work7

open Finset MeasureTheory Model
open scoped Classical
noncomputable section

private def radius (N : ℕ) : ℝ := 1 / (N:ℝ)
def endpoints (N : ℕ) : Finset UnitAddCircle :=
  {((radius N : ℝ) : UnitAddCircle), ((-radius N : ℝ) : UnitAddCircle)}

lemma frontier_block {N : ℕ} :
    frontier (block N) ⊆ (endpoints N : Set UnitAddCircle) := by
  intro t ht
  have h : ‖t‖ = radius N := frontier_le_subset_eq continuous_norm continuous_const ht
  obtain ⟨r, hr, hn⟩ : ∃ r : ℝ, (r : UnitAddCircle) = t ∧ |r| = ‖t‖ := by
    induction t using QuotientAddGroup.induction_on with
    | _ t =>
      refine ⟨t - round t, ?_, UnitAddCircle.norm_eq.symm⟩
      have hz : ((round t : ℝ) : UnitAddCircle) = 0 :=
        (AddCircle.coe_eq_zero_iff 1).mpr ⟨round t, by simp⟩
      rw [AddCircle.coe_sub, hz, sub_zero]
  have hpos : 0 ≤ radius N := by unfold radius; positivity
  have ha : |r| = |radius N| := by rwa [abs_of_nonneg hpos, ← h]
  rcases eq_or_eq_neg_of_abs_eq ha with he | he
  · simp [endpoints, ← hr, he, abs_of_nonneg hpos]
  · simp [endpoints, ← hr, he, abs_of_nonneg hpos]

/-- Use the closed blocking arc and its two boundary points. -/
@[expose] def speedRow {d : ℕ} (N : ℕ) (a : Vec d) (q : ℕ) (ha : a ≠ 0) (hq : 0 < q) : Row d where
  a := a
  nz := ha
  q := q
  pos := hq
  forbid := block N
  measurable := measurableSet_le continuous_norm.measurable measurable_const
  ends := endpoints N
  boundary := frontier_block

@[simp] lemma speedRow_a {d : ℕ} (N : ℕ) (a : Vec d) (q : ℕ)
    (ha : a ≠ 0) (hq : 0 < q) : (speedRow N a q ha hq).a = a := rfl

@[simp] lemma speedRow_q {d : ℕ} (N : ℕ) (a : Vec d) (q : ℕ)
    (ha : a ≠ 0) (hq : 0 < q) : (speedRow N a q ha hq).q = q := rfl

@[simp] lemma speedRow_forbid {d : ℕ} (N : ℕ) (a : Vec d) (q : ℕ)
    (ha : a ≠ 0) (hq : 0 < q) : (speedRow N a q ha hq).forbid = block N := rfl

lemma speedRow_ends_card {d : ℕ} (N : ℕ) (a : Vec d) (q : ℕ)
    (ha : a ≠ 0) (hq : 0 < q) : (speedRow N a q ha hq).ends.card ≤ 2 := by
  change (endpoints N).card ≤ 2
  unfold endpoints
  exact (card_insert_le _ _).trans (by simp)

lemma actual_avoidance {N d M : ℕ} {B : Speeds} (b : Vec d)
    (v : Fin B.card ≃ ↥B) (R : Fin B.card → Row d) (hM : 0 < M)
    (hq : ∀ i, (R i).q ∣ M ∧ ((R i).q:ℤ) * ((v i).val:ℤ) = dot (R i).a b ∧
      (R i).forbid = block N) :
    volume.real (actualSet b M R) = avoidance N B := by
  let S : Set UnitAddCircle := {t | ∀ u ∈ B, 1/(N:ℝ) < ‖u • t‖}
  have hphase (i : Fin B.card) (t : UnitAddCircle) :
      phase M (R i) (orbit b t) = (v i).val • (M • t) := by
    rw [phase, Work2.pairing, ← (hq i).2.1]
    simp only [← natCast_zsmul, ← mul_smul, ← Int.natCast_mul]
    rw [← Nat.mul_assoc, Nat.div_mul_cancel (hq i).1, Nat.mul_comm M]
  have hset : actualSet b M R = (fun t : UnitAddCircle => (M:ℤ) • t) ⁻¹' S := by
    ext t
    change (∀ i, phase M (R i) (orbit b t) ∉ (R i).forbid) ↔
      ∀ u ∈ B, 1/(N:ℝ) < ‖u • ((M:ℤ) • t)‖
    simp only [hphase, hq, block, Set.mem_ofPred_eq, not_le, natCast_zsmul]
    exact ⟨fun h u hu => by simpa using h (v.symm ⟨u, hu⟩),
      fun h i => h _ (v i).property⟩
  have hMeas : MeasurableSet S := by
    have he : S = ⋂ u : ↥B, {t : UnitAddCircle | 1/(N:ℝ) < ‖u.val • t‖} := by
      ext t
      simp [S]
    rw [he]
    exact MeasurableSet.iInter (fun u => measurableSet_lt measurable_const (by fun_prop))
  rw [hset, (Measure.measurePreserving_zsmul volume
    (show (M:ℤ) ≠ 0 by exact_mod_cast hM.ne')).measureReal_preimage hMeas.nullMeasurableSet]
  rfl

@[expose] def comparisonError (n : ℕ) : ℝ := 1 / (n:ℝ)^12

private lemma n_power {n x r : ℕ} (hn : 1 ≤ n) (hlog : (2*n)^32 ≤ 2^x) (hr : r ≤ 32) :
    n^r ≤ 2^x :=
  ((Nat.pow_le_pow_right (by omega : 0 < n) hr).trans
    (Nat.pow_le_pow_left (by omega : n ≤ 2*n) 32)).trans hlog

private lemma cutoff_bound {d m n x : ℕ} (R : Fin m → Row d) (hn : 1 ≤ n)
    (hx : 2^32 ≤ x) (hd : d ≤ x) (hm : m ≤ n) (hlog : (2*n)^32 ≤ 2^x)
    (he : ∀ i, (R i).ends.card ≤ 2) (ha : ∀ i, size (R i).a ≤ 2^x) :
    cutoff R (comparisonError n) * (2^x)^(x^110) ≤ 2^(x^114) := by
  let Q := (2:ℕ)^x
  have hQ : 1 ≤ Q := Nat.one_le_pow _ _ (by decide)
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  have h1000 : 1000 ≤ Q := (show 1000 ≤ x by omega).trans (Nat.le_of_lt (Nat.lt_pow_self (by decide)))
  have hb := Work2.budget hx hlog
  have hn' : 2*n + 1 ≤ Q := (show 2*n+1 ≤ 5*n+1 by omega).trans hb.2
  have hdd : d^2 ≤ Q := by
    have hmul : x*x ≤ x*(x*(5*n)) := by
      exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (by omega))
    simpa [pow_two] using (Nat.mul_le_mul hd hd).trans (hmul.trans hb.1)
  have hcost : cost R ≤ Q^2 := by
    have hsum : (∑ i, (R i).ends.card * size (R i).a) ≤ m * (2*Q) := by
      calc
        _ ≤ ∑ _ : Fin m, 2*Q := sum_le_sum fun i _ => Nat.mul_le_mul (he i) (ha i)
        _ = _ := by simp
    unfold cost
    calc
      _ ≤ (2*n+1)*Q := by
        have h := hsum.trans (Nat.mul_le_mul_right (2*Q) hm)
        rw [show n * (2 * Q) = (2 * n) * Q by ring] at h
        rw [add_mul, one_mul]
        omega
      _ ≤ _ := by simpa [pow_two] using Nat.mul_le_mul_right Q hn'
  have hcut : cutoff R (comparisonError n) ≤ Q^5 := by
    apply Nat.ceil_le.mpr
    have hd' : (d:ℝ)^2 ≤ Q := by exact_mod_cast hdd
    have hc' : (cost R : ℝ) ≤ (Q:ℝ)^2 := by exact_mod_cast hcost
    have h₁ : (1000:ℝ) ≤ Q := by exact_mod_cast h1000
    have h₂ : (n:ℝ)^24 ≤ Q := by exact_mod_cast n_power hn hlog (show 24 ≤ 32 by decide)
    push_cast
    calc
      _ = 1000 * (d:ℝ)^2 * (cost R:ℝ) * (n:ℝ)^24 := by
        unfold comparisonError
        field_simp
      _ ≤ (Q:ℝ) * Q^2 * Q^2 := by
        calc
          _ ≤ (Q:ℝ) * Q * (Q:ℝ)^2 * Q := by gcongr
          _ = _ := by ring
      _ = _ := by ring
  have hpow : 5*x + x*x^110 ≤ x^114 := by
    have h₁ : x ≤ x^111 := Nat.le_self_pow (by decide) _
    have h₂ : 6 ≤ x^3 := (show 6 ≤ x by omega).trans (Nat.le_self_pow (by decide) _)
    calc
      _ = 5*x + x^111 := by rw [mul_comm x (x^110), ← pow_succ x 110]
      _ ≤ 6*x^111 := by omega
      _ ≤ x^3*x^111 := Nat.mul_le_mul_right _ h₂
      _ = _ := by rw [← pow_add]
  refine (Nat.mul_le_mul_right _ hcut).trans ?_
  unfold Q
  rw [← pow_mul, ← pow_mul, ← pow_add, mul_comm x 5]
  exact Nat.pow_le_pow_right (by decide) hpow

/-- Compare at the current complexity after the short-relation test. -/
lemma rows_close {d n X J x m M : ℕ} {β : ℝ} (b : Vec d) (R : Fin m → Row d)
    (hp : Params n X J β) (hx : X ≤ x) (hd : 1 ≤ d) (hd' : d ≤ dim β J)
    (hM : 1 ≤ M) (hm : m ≤ n) (hf : FreeTo b (2^(x^114)))
    (hq : ∀ i, (R i).q ∣ M ∧ (R i).q ≤ 2^x) (ha : ∀ i, size (R i).a ≤ 2^x)
    (he : ∀ i, (R i).ends.card ≤ 2) :
    close b M R (comparisonError n) := by
  have hn : 1 ≤ n := by have := hp.large; omega
  have hnR : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hxr := hp.scale.trans hx
  have hdx : d ≤ x := hd'.trans (by have := hp.room; omega)
  have hlog := hp.length.trans (Nat.pow_le_pow_right (by decide) hx)
  have h₁ : 1 ≤ (n:ℝ)^12 := one_le_pow₀ hnR
  have h₂ : (n:ℝ)^12 ≤ 2^x := by exact_mod_cast n_power hn hlog (show 12 ≤ 32 by decide)
  apply Height.comparison b R (comparisonError n) hn hd (Nat.one_le_pow _ _ (by decide) : 1 ≤ (2:ℕ)^x) hM
    hxr hdx hlog le_rfl (by unfold comparisonError; positivity)
  · exact div_le_one (by positivity) |>.mpr h₁
  · unfold comparisonError
    rw [div_mul_eq_mul_div, one_mul]
    exact (le_div_iff₀ (by positivity)).mpr (by simpa using h₂)
  · exact hq
  · exact (card_filter_le _ _).trans (by simp; omega)
  · exact fun a h => hf a (h.trans (cutoff_bound R hn hxr hdx hm hlog he ha))

private lemma error_le_eta {n X J : ℕ} {β : ℝ} (hp : Params n X J β) : comparisonError n ≤ eta β := by
  have hn : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by have := hp.large; omega)
  unfold comparisonError eta
  have h := hp.betan
  have h₁ : 1 / (n:ℝ)^12 ≤ 1 / (n:ℝ) :=
    one_div_le_one_div_of_le (by positivity) (le_self_pow₀ hn (by decide))
  have h₂ : 1 / (n:ℝ) ≤ β := (div_le_iff₀ (by positivity)).mpr h
  linarith [hp.beta]

/-- Build the same rows for the identities and the formal avoidance bound. -/
lemma finish {n X J d x : ℕ} {β : ℝ} {V B : Speeds} {b : Vec d}
    (hp : Params n X J β) (hV : Valid (n+1) V) (hBV : B ⊆ V) (hB : B.Nonempty)
    (hr : Represents B b x) (hd' : d ≤ dim β J) (hx : X ≤ x) (hcap : x ≤ cap β J X)
    (hf : FreeTo b (2^(x^114))) (hav : avoidance (n+1) B ≤ eta β) :
    ∃ (B : Speeds) (d M : ℕ) (b : Vec d) (v : Fin B.card ≃ ↥B) (R : Fin B.card → Row d),
      B.Nonempty ∧ B ⊆ V ∧ 1 ≤ d ∧ d ≤ dim β J ∧ 1 ≤ M ∧
      (∀ i, ∃ u ∈ B, b i = (u:ℤ)) ∧
      (∀ i, (R i).q ∣ M ∧ (R i).q ≤ 2^(cap β J X) ∧ size (R i).a ≤ 2^(cap β J X) ∧
        ((R i).q:ℤ) * ((v i).val:ℤ) = dot (R i).a b ∧ (R i).forbid = block (n+1)) ∧
      volume.real (formalSet M R) ≤ 2 * eta β := by
  let v := B.equivFin.symm
  choose a q hq hq' ha he using hr.2
  have nz (u : ℕ) (hu : u ∈ B) : a u hu ≠ 0 := by
    intro hz
    have h := he u hu
    rw [hz] at h
    simp [dot] at h
    exact (hV.1 u (hBV hu)).ne'
      (h.resolve_left (show q u hu ≠ 0 by have := hq u hu; omega))
  have hd : 1 ≤ d := by
    by_contra! h
    obtain ⟨u, hu⟩ := hB
    exact nz u hu (funext fun i => False.elim (by have := i.isLt; omega))
  let R : Fin B.card → Row d := fun i =>
    speedRow (n+1) (a (v i).val (v i).property) (q (v i).val (v i).property)
      (nz _ _) (hq _ _)
  let M := Work2.period R
  have hM := Work2.period_pos R
  have hdiv := Work2.divides_period R
  have hm : B.card ≤ n := (card_le_card hBV).trans (by have := hV.2; omega)
  have hcomp := rows_close b R hp hx hd hd' hM hm hf
    (fun i => ⟨hdiv i, hq' _ _⟩) (fun i => ha _ _) (fun _ => speedRow_ends_card _ _ _ _ _)
  have hactual := actual_avoidance b v R hM (fun i => ⟨hdiv i, he _ _, rfl⟩)
  have hη := error_le_eta hp
  have hcap' : (2:ℕ)^x ≤ 2^(cap β J X) := Nat.pow_le_pow_right (by decide) hcap
  refine ⟨B, d, M, b, v, R, hB, hBV, hd, hd', hM, hr.1,
    fun i => ⟨hdiv i, (hq' _ _).trans hcap', (ha _ _).trans hcap', he _ _, rfl⟩, ?_⟩
  have hc := (abs_sub_le_iff.mp hcomp).2
  rw [hactual] at hc
  linarith

end
end Height.Work7
