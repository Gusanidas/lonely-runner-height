module

public import Height.Task2.Sparse

/-!
Apply the digit theorem separately at each base point z. We integrate only the
resulting inequalities for finite sums of translated indicators and densities.
The chosen certificates never have to vary measurably with z.
-/

@[expose] public section
noncomputable section
namespace Height.Work2
open MeasureTheory Finset Real
open scoped ComplexConjugate
local notation "𝕋" => UnitAddCircle

variable {d m M x n Q F : ℕ} {R : Fin m → Row d} {μ : ℝ} {b : Vec d}

lemma mask_support (d M : ℕ) : support d M 1 = ∅ := by
  apply eq_empty_of_forall_notMem
  intro i hi
  have h : i.2.val ∣ 1 := (mem_filter.mp hi).2
  exact (Nat.mem_primeFactors.mp i.2.property).1.ne_one (Nat.eq_one_of_dvd_one h)

/-- One constant test accounts for every integral mask, including when the word is empty. -/
lemma tests (hd : d ≤ x) (hq : ∀ j, (R j).q ∣ M ∧ (R j).q ≤ 2^x) (z : Torus d) :
    ∃ test : Fin ((extra R).card + 1) → Word (@alph d M) → Bool,
      (∀ j, ∃ J : Finset (Digit d M), J.card ≤ x * (x+1) ∧ Reads J (test j)) ∧
      ∀ w, (∀ j, test j w = true) ↔ z + shift w ∈ formalSet M R := by
  classical
  let ok (j : Fin m) (w : Word (@alph d M)) := phase M (R j) (z + shift w) ∉ (R j).forbid
  let masks (w : Word (@alph d M)) := ∀ j, (R j).q = 1 → ok j w
  let e := (extra R).equivFin.symm
  let test : Fin ((extra R).card + 1) → Word (@alph d M) → Bool :=
    Fin.cons (fun w => decide (masks w)) (fun j w => decide (ok (e j).val w))
  have he (j : Fin m) (u v : Word (@alph d M))
      (h : ∀ i ∈ support d M (R j).q, u i = v i) : ok j u = ok j v := by
    unfold ok
    rw [show phase M (R j) (z + shift u) = phase M (R j) (z + shift v) from
      local_phase (hq j).1 z u v h]
  refine ⟨test, ?_, ?_⟩
  · intro j
    cases j using Fin.cases with
    | zero =>
      refine ⟨∅, by simp, ?_⟩
      intro u v _
      have hh : masks u = masks v := by
        apply propext
        exact forall_congr' fun j => forall_congr' fun hj => Iff.of_eq (he j u v (by
          rw [hj, mask_support]; simp))
      simp [test, hh]
    | succ j =>
      let k := (e j).val
      refine ⟨support d M (R k).q, support_card (R k).pos (hq k).2 hd, ?_⟩
      intro u v h
      simp only [test, Fin.cons_succ]
      simp [he k u v h, k]
  · intro w
    rw [Fin.forall_fin_succ]
    simp only [test, Fin.cons_zero, Fin.cons_succ, decide_eq_true_eq]
    constructor
    · rintro ⟨hm, hx⟩ j
      by_cases hj : (R j).q = 1
      · exact hm j hj
      let k : ↥(extra R) := ⟨j, mem_filter.mpr ⟨mem_univ _, hj⟩⟩
      have hk := hx (e.symm k)
      rw [e.apply_symm_apply] at hk
      exact hk
    · exact fun h => ⟨fun j _ => h j, fun j => h _⟩

lemma sandwich {W : Type} [Fintype W] (f g l u : W → ℝ) {ε : ℝ}
    (hg : ∀ w, 0 ≤ g w) (hl : ∀ w, l w ≤ f w ∧ f w ≤ u w)
    (h₁ : (∑ w, l w * g w) = ∑ w, l w) (h₂ : (∑ w, u w * g w) = ∑ w, u w)
    (he : (∑ w, (u w - l w)) ≤ ε) :
    |(∑ w, f w * g w) - ∑ w, f w| ≤ ε := by
  rw [sum_sub_distrib] at he
  have ha : (∑ w, l w) ≤ ∑ w, f w := sum_le_sum fun w _ => (hl w).1
  have hb : (∑ w, f w) ≤ ∑ w, u w := sum_le_sum fun w _ => (hl w).2
  have hc : (∑ w, l w * g w) ≤ ∑ w, f w * g w :=
    sum_le_sum fun w _ => mul_le_mul_of_nonneg_right (hl w).1 (hg w)
  have hd : (∑ w, f w * g w) ≤ ∑ w, u w * g w :=
    sum_le_sum fun w _ => mul_le_mul_of_nonneg_right (hl w).2 (hg w)
  rw [abs_le]
  constructor <;> linarith

lemma integrate_shifts {W : Type} [Fintype W] [Nonempty W]
    (s : W → Torus d) {f g : Torus d → ℝ} (hf : Integrable f) (hg : Integrable g)
    {ε : ℝ} (h : ∀ z, |(∑ w, f (z + s w)) - ∑ w, g (z + s w)| ≤ ε * Fintype.card W) :
    |(∫ z, f z) - ∫ z, g z| ≤ ε := by
  have iden (u : Torus d → ℝ) (hu : Integrable u) :
      (∫ z, ∑ w, u (z + s w)) = Fintype.card W * ∫ z, u z := by
    rw [integral_finsetSum _ (fun w _ => hu.comp_add_right (s w))]
    simp [integral_add_right_eq_self, nsmul_eq_mul]
  have h₁ (u : Torus d → ℝ) (hu : Integrable u) : Integrable (fun z => ∑ w, u (z + s w)) :=
    integrable_finsetSum _ fun w _ => hu.comp_add_right (s w)
  have hh := norm_integral_le_of_norm_le (μ := volume)
    (f := fun z : Torus d => (∑ w, f (z + s w)) - ∑ w, g (z + s w))
    (integrable_const (ε * Fintype.card W)) (Filter.Eventually.of_forall fun z =>
      by rw [Real.norm_eq_abs]; exact h z)
  rw [integral_sub (h₁ f hf) (h₁ g hg), iden f hf, iden g hg, ← mul_sub, Real.norm_eq_abs,
    abs_mul, abs_of_nonneg (Nat.cast_nonneg _), integral_const, probReal_univ, one_smul, mul_comm ε] at hh
  exact le_of_mul_le_mul_left hh (by positivity)

lemma density_error (dig : DigitGoal) (hx : 2^32 ≤ x) (hd : d ≤ x) (hn : (2*n)^32 ≤ 2^x)
    (hQ : 1 ≤ Q) (hQ' : Q ≤ 2^x) (hp : 0 < μ) (hu : μ ≤ 1) (hμ : 1 ≤ μ * 2^x)
    (hq : ∀ j, (R j).q ≤ Q) (hc : (extra R).card ≤ 5*n)
    (hf : FreeTo b (F * Q^(x^110))) :
    |(∫ z in formalSet (period R) R, density b (F * period R) z) -
      volume.real (formalSet (period R) R)| ≤ μ/8 := by
  let S := formalSet (period R) R
  let D := F * period R
  let W := Word (@alph d (period R))
  have : Nonempty W := ⟨fun i => ⟨0, alph_pos i⟩⟩
  have hi : Integrable (density b D) := by
    simpa [density] using! limited_integrable b D Set.univ
  have hs : MeasurableSet S := formal_meas _ _
  rw [← integral_indicator hs, ← integral_indicator_one hs]
  apply integrate_shifts (shift (d := d) (M := period R)) (hi.indicator hs)
    ((integrable_const _).indicator hs)
  intro z
  have hq' (j) := (hq j).trans hQ'
  obtain ⟨test, ht, he⟩ := tests hd (fun j => ⟨divides_period R j, hq' j⟩) z
  obtain ⟨l, hl, u, hu', hb, hg⟩ := dig x μ hx hp hu hμ (Digit d (period R)) alph
    (digit_count hx hd hn hq' hc) (fun i => ⟨alph_pos i, (alph_le hQ hq i).trans hQ'⟩)
    _ test (by have := (budget hx hn).2; omega) ht
  let f (w : W) : ℝ := S.indicator 1 (z + shift w)
  let g (w : W) := density b D (z + shift w)
  have hfg (w : W) : S.indicator (density b D) (z + shift w) = f w * g w := by
    by_cases hw : z + shift w ∈ S <;> simp [f, g, hw]
  have htest (w : W) : l w ≤ f w ∧ f w ≤ u w := by
    have hw := hb w
    by_cases h : z + shift w ∈ S
    · simpa [f, (he w).mpr h, h] using hw
    · simpa [f, mt (he w).mp h, h] using hw
  simp_rw [hfg]
  exact sandwich f g l u (fun w => density_nonneg _ _ _) htest
    (sparse_exact (period_pos R) hQ (alph_le hQ hq) hf z l hl)
    (sparse_exact (period_pos R) hQ (alph_le hQ hq) hf z u hu') hg

theorem comparison (dig : DigitGoal) : ComparisonGoal := by
  intro n d m x M Q b R μ _hn hd hQ hM hx hdx hn hQ' hp hu hμ hq hc hf
  apply change_period b μ hM (fun j => (hq j).1)
  have hf' : FreeTo b (cutoff R μ) := fun a ha => hf a
    (ha.trans (Nat.le_mul_of_pos_right _ (by positivity)))
  have h₁ := basic_error hd (period_pos R) (divides_period R) hp hu le_rfl hf'
  have h₂ := density_error dig hx hdx hn hQ hQ' hp hu hμ (fun j => (hq j).2) hc hf
  unfold close
  refine (abs_sub_le _ _ _).trans ((add_le_add h₁ h₂).trans ?_)
  linarith

end Height.Work2
