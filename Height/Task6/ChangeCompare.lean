module

public import Height.Task6.ChangeTime

/-! Uniform comparison for two raw change events at a fixed shift. -/
@[expose] public section
noncomputable section
namespace Height.Work6

open MeasureTheory Finset
open scoped symmDiff Classical
local notation "𝕋" => UnitAddCircle

def changeRow {d : ℕ} (j : Fin d) (N : ℕ) (y : 𝕋) : Row d where
  a := unitVec j
  nz := unitVec_ne_zero j
  q := 1
  pos := by decide
  forbid := (changeSet (Model.block N) y)ᶜ
  measurable := (changeSet_meas (isClosed_le continuous_norm continuous_const).measurableSet y).compl
  ends := let r : ℝ := radius N; {(r:𝕋), ((-r:ℝ):𝕋), (r:𝕋)-y, ((-r:ℝ):𝕋)-y}
  boundary := by
    intro t ht
    simp only [frontier_compl, changeSet, symmDiff_def, sdiff_eq] at ht
    have hB : frontier (Model.block N) ⊆ {z | ‖z‖ = radius N} :=
      frontier_le_subset_eq continuous_norm continuous_const
    have hS : frontier (shiftSet (Model.block N) y) ⊆ {z | ‖z+y‖ = radius N} := by
      change frontier {z : 𝕋 | ‖z+y‖ ≤ radius N} ⊆ _
      exact frontier_le_subset_eq
        (by fun_prop : Continuous (fun z : 𝕋 => ‖z+y‖)) continuous_const
    have he : t ∈ frontier (Model.block N) ∨ t ∈ frontier (shiftSet (Model.block N) y) := by
      rcases (frontier_union_subset _ _ ht) with hl | hr
      · rcases (frontier_inter_subset _ _ hl.1) with h | h
        · exact .inl h.1
        · exact .inr (by simpa only [frontier_compl] using h.2)
      · rcases (frontier_inter_subset _ _ hr.2) with h | h
        · exact .inr h.1
        · exact .inl (by simpa only [frontier_compl] using h.2)
    change t ∈ ({(radius N : 𝕋), ((-radius N : ℝ):𝕋),
      (radius N : 𝕋)-y, ((-radius N : ℝ):𝕋)-y} : Finset 𝕋)
    rcases he with h | h
    · have hmem := norm_eq_mem_ends (hB h)
      simp only [mem_insert, mem_singleton] at hmem ⊢
      tauto
    · have hmem := norm_eq_mem_ends (hS h)
      simp only [mem_insert, mem_singleton] at hmem ⊢
      rcases hmem with hp | hm
      · exact .inr (.inr (.inl (eq_sub_of_add_eq hp)))
      · exact .inr (.inr (.inr (eq_sub_of_add_eq hm)))

theorem changeRow_size {d : ℕ} (j : Fin d) (N : ℕ) (h : 𝕋) :
    size (changeRow j N h).a ≤ 1 := unitVec_size j

theorem changeRow_endCount {d : ℕ} (j : Fin d) (N : ℕ) (h : 𝕋) :
    (changeRow j N h).ends.card ≤ 4 := by
  unfold changeRow
  calc
    _ ≤ _ := card_insert_le _ _
    _ ≤ _ := Nat.add_le_add_right (card_insert_le _ _) _
    _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right (card_insert_le _ _) _) _
    _ = _ := by simp

theorem phase_changeRow {d : ℕ} (j : Fin d) (N : ℕ) (h : 𝕋) (z : Torus d) :
    phase 1 (changeRow j N h) z = z j := by
  change phase 1 (outsideRow j 1 (by decide) 0 false) z = z j
  rw [phase_outsideRow]
  simp

theorem pair_free {d x u v : ℕ} {b : Vec d} (huv : u ≠ v)
    (h : ¬ Model.Exceptional b x {u,v}) :
    FreeTo (![ (u:ℤ), (v:ℤ) ] : Vec 2) (2^(x^114)) := by
  intro a ha he
  by_contra haz
  apply h
  let f (w : ℕ) := if w = u then a 0 else a 1
  have hf (w : ℕ) : (f w).natAbs ≤ 2^(x^114) := by
    by_cases hw : w = u <;> simp [f, hw, Work2.size_le.mp ha]
  have hsum :
      (∑ w ∈ ({u,v} : Speeds), f w * (w:ℤ)) = 0 := by
    simp [f, huv, huv.symm, sum_insert, dot, Fin.sum_univ_two] at he ⊢
    exact he
  refine ⟨f, 0, ?_, fun w _ => hf w, by simp [size], by simpa [dot] using hsum⟩
  by_contra! hf0
  apply haz
  funext i
  fin_cases i
  · simpa [f] using hf0 u (by simp)
  · simpa [f, huv.symm] using hf0 v (by simp)

theorem change_pair_independent {n X J x d u v : ℕ} {β : ℝ} {b : Vec d}
    (p : Model.Params n X J β) (hx : X ≤ x) (hu : 0 < u) (hv : 0 < v) (huv : u ≠ v)
    (he : ¬ Model.Exceptional b x {u,v}) (h : 𝕋) :
    volume.real (changeSet (blocked (n+1) u) h ∩ changeSet (blocked (n+1) v) h) ≤
      changeMass (blocked (n+1) u) h * changeMass (blocked (n+1) v) h + (n:ℝ)⁻¹^12 := by
  let c : Vec 2 := ![(u:ℤ),(v:ℤ)]
  let E (j : Fin 2) := changeSet (Model.block (n+1)) (c j • h)
  let R (j : Fin 2) := changeRow j (n+1) (c j • h)
  have hc := compare_rows p hx (by decide : 1 ≤ 2) (by have := p.scale; omega : 2 ≤ x)
    (M := 1) (by decide) c R (by
      rw [Fintype.card_fin]; have := p.large; omega)
    (fun j => ⟨one_dvd 1, Nat.one_le_pow _ _ (by decide)⟩)
    (fun j => ⟨(changeRow_size j _ _).trans (Nat.one_le_pow _ _ (by decide)),
      changeRow_endCount ..⟩)
    (pair_free huv he)
  have hproduct : rowEvent 1 R = Set.univ.pi E := by
    ext z
    simp only [Set.mem_pi, Set.mem_univ, forall_const]
    change (∀ j, phase 1 (R j) z ∉ (R j).forbid) ↔ _
    refine forall_congr' fun j => ?_
    rw [show phase 1 (R j) z = z j from phase_changeRow ..]
    change z j ∉ (E j)ᶜ ↔ z j ∈ E j
    simp
  have ht (v : ℕ) :
      (fun t : 𝕋 => (v:ℤ) • t) ⁻¹' changeSet (Model.block (n+1)) ((v:ℤ) • h) =
        changeSet (blocked (n+1) v) h := by
    ext t
    simp [changeSet, shiftSet, symmDiff_def, blocked, radius, Model.block, smul_add]
  have hact : orbit c ⁻¹' rowEvent 1 R =
      changeSet (blocked (n+1) u) h ∩ changeSet (blocked (n+1) v) h := by
    rw [hproduct, ← ht u, ← ht v]
    ext t
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Fin.forall_fin_two,
      Set.mem_inter_iff]
    rfl
  have hp (v : ℕ) (hv : 0 < v) :
      volume.real (changeSet (Model.block (n+1)) ((v:ℤ) • h)) =
        changeMass (blocked (n+1) v) h := by
    have hm := Measure.measurePreserving_zsmul (volume : Measure 𝕋)
      (by exact_mod_cast hv.ne' : (v:ℤ) ≠ 0)
    have hM : MeasurableSet (Model.block (n+1)) :=
      (isClosed_le continuous_norm continuous_const).measurableSet
    rw [changeMass, ← ht, hm.measureReal_preimage (changeSet_meas hM _).nullMeasurableSet]
  have hvol : volume.real (Set.univ.pi E) = volume.real (E 0) * volume.real (E 1) := by
    simp only [measureReal_def, volume_pi_pi, Fin.prod_univ_two, ENNReal.toReal_mul]
  rw [hact, hproduct, hvol] at hc
  change |volume.real _ - volume.real (changeSet (Model.block (n+1)) ((u:ℤ) • h)) *
    volume.real (changeSet (Model.block (n+1)) ((v:ℤ) • h))| ≤ _ at hc
  rw [hp u hu, hp v hv] at hc
  linarith only [(abs_le.mp hc).2]

end Height.Work6
