module

public import Height.Task1.Levels

@[expose] public section

namespace Height.Work1
open Finset Real LonelyRunner.FirstFailure.ThreeSpeed
noncomputable section
open scoped Classical

variable {σ t : ℝ} {N p a j r e : ℕ} {V S : Speeds}

lemma level_lower (H : GrowthInput σ N V S) (sig : 0 < σ) (hp : p.Prime)
    (hd : p^j ∣ divisor S) (hj : a+r < j) (je : j ≤ e)
    (cut : 2*(missing V S:ℝ)/σ < (p:ℝ)^(r+1))
    (pass : Pass (V \ moving V (p^(a+1))) N t) :
    σ/2 ≤ ∑ v ∈ moving V (p^e) \ moving V (p^a), charge (error N t) p r j v := by
  let D := p^j
  let _ : NeZero D := ⟨(pow_pos hp.pos j).ne'⟩
  let W := moving V (p^e) \ moving V (p^a)
  let A := moving V D
  let s : ℝ := missing V S
  let x := error N t
  let base := 2/(N:ℝ) + σ/(2*s)
  have hN : 0 < N := by have := H.valid.2; omega
  have hn : (0:ℝ) < N := by exact_mod_cast hN
  have hs : 0 < s := Nat.cast_pos.mpr H.deficit
  have dp : (0:ℝ) < D := Nat.cast_pos.mpr (NeZero.pos _)
  have bp : 0 ≤ base := by unfold base; positivity
  have cov (z : ZMod D) (_ : z ∈ univ) : ∃ v ∈ A, z ∈ hits D v N t := by
    obtain ⟨v,hv,hit⟩ := cover_hit H.cover (t + z.val/(D:ℝ))
    have mv : v ∈ A := by
      by_contra nm
      have dv : D ∣ v := by_contra fun h => nm (mem_moving.mpr ⟨hv,h⟩)
      have nm' : v ∉ moving V (p^(a+1)) :=
        fun h => nm (moving_mono (pow_dvd_pow p (show a+1 ≤ j by omega)) h)
      have eq : z.val ≡ 0 [MOD period D v] := by rw [(period_one v).mpr dv]; exact Nat.modEq_one
      obtain ⟨m,hm⟩ := (hit_mod (t := t) eq).mp hit
      simp only [phase,Nat.cast_zero,zero_div,add_zero] at hm
      exact (pass _ (mem_sdiff.mpr ⟨hv,nm'⟩) m).not_ge hm
    exact ⟨v,mv,mem_hits.mpr hit⟩
  have per (v) (hv : v ∈ A) :
      ((hits D v N t).card:ℝ) ≤ (base + if v ∈ W then charge x p r j v else 0)*D := by
    have nn : 0 ≤ (if v ∈ W then charge x p r j v else 0) := by
      split <;> first | exact charge_nonneg .. | exact le_rfl
    rcases (hits D v N t).eq_empty_or_nonempty with h | ⟨z,hz⟩
    · rw [h,card_empty,Nat.cast_zero]
      exact mul_nonneg (add_nonneg bp nn) dp.le
    obtain ⟨hv',nd⟩ := mem_moving.mp hv
    obtain ⟨i,ip,eq,vi⟩ := level_period hp (H.valid.1 v hv') nd
    refine (count_hits (D := D) hn v t).trans (mul_le_mul_of_nonneg_right ?_ dp.le)
    rw [show period D v = p^i from eq]
    by_cases ir : i ≤ r
    · have vw : v ∈ W := by
        refine mem_sdiff.mpr ⟨moving_mono (pow_dvd_pow p je) hv,?_⟩
        intro m
        have le : a ≤ v.factorization p := by omega
        exact (mem_moving.mp m).2 ((hp.pow_dvd_iff_le_factorization (H.valid.1 v hv').ne').mpr le)
      have err : x (p^i*v) ≤ (↑(p^i:ℕ):ℝ) := by
        rw [← eq]
        exact hit_error hn hz
      rw [ite_eq_left vw]
      have c : 1/(↑(p^i:ℕ):ℝ) ≤ charge x p r j v := by
        unfold charge
        have h := single_le_sum (s := Icc 1 r)
          (f := fun l => if v.factorization p + l = j ∧ x (p^l*v) ≤ (↑(p^l:ℕ):ℝ)
            then 1/(↑(p^l:ℕ):ℝ) else 0)
          (fun _ _ => by split <;> positivity) (mem_Icc.mpr ⟨ip,ir⟩)
        rwa [ite_eq_left ⟨vi,err⟩] at h
      exact add_le_add (le_add_of_nonneg_right (by positivity)) c
    · have h : 2*s/σ < (↑(p^i:ℕ):ℝ) := by
        rw [Nat.cast_pow]
        exact cut.trans_le (pow_le_pow_right₀ (by exact_mod_cast hp.one_le) (by omega))
      have pp := hp.pos
      have inv : 1/(↑(p^i:ℕ):ℝ) ≤ σ/(2*s) := by
        rw [div_lt_iff₀ sig] at h
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        linarith
      exact le_trans (add_le_add_right inv _) (le_add_of_nonneg_right nn)
  have cnt := card_cover (F := fun v => hits D v N t) cov
  rw [card_univ,ZMod.card] at cnt
  have all := cnt.trans (sum_le_sum per)
  rw [← sum_mul, sum_add_distrib, sum_const, nsmul_eq_mul,
    ← sum_filter (fun v => v ∈ W) (charge x p r j)] at all
  have h := le_of_mul_le_mul_right ((one_mul (D:ℝ)).le.trans all) dp
  have size : (A.card:ℝ) ≤ s := Nat.cast_le.mpr (card_le_card (moving_subset hd))
  have cost : (A.card:ℝ)*base ≤ 1-σ/2 := by
    refine (mul_le_mul_of_nonneg_right size bp).trans ?_
    unfold base
    rw [mul_add, show s*(σ/(2*s)) = σ/2 by field_simp]
    have m : s ≤ (1-σ)*N/2 := H.margin
    field_simp
    linarith
  have sub : A.filter (fun v => v ∈ W) ⊆ W := fun _ h => (mem_filter.mp h).2
  exact le_trans (by linarith only [cost,h]) (sum_le_sum_of_subset_of_nonneg sub
    (fun _ _ _ => charge_nonneg ..))

end
end Height.Work1
