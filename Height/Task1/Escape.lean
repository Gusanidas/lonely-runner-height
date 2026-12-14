module

public import Height.Task1.Rows
public import Height.Task1.Factors

@[expose] public section

namespace Height.Work1
open Finset
noncomputable section

variable {D : ℕ} [NeZero D] {V : Speeds} {N t X Y b η : ℝ}

lemma Fresh.mono {Ω ι : Type*} [Fintype Ω] [DecidableEq Ω] {K : Finset ι}
    {E : ι → Finset Ω} {P : ι → Finset ℕ} {Q : Finset ℕ} {F : Finset Ω}
    {a b : ℝ} (h : Fresh K E P Q F a) (hab : a ≤ b) : Fresh K E P Q F b :=
  fun A ha dis => (h A ha dis).trans (mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg _))

/-- Combine prime rows, individual short composite events and long
events. No assumption of independence between the long events is used. -/
theorem escape_rows (P C L : Speeds)
    (hn : 0 < N) (hy : 0 ≤ Y) (hx : 0 < X) (hxy : X < Y^7)
    (large : ∀ p ∈ D.primeFactors, Y ≤ p)
    (he : 0 ≤ η) (he' : 14*η ≤ 1/2)
    (pr : ∀ p ∈ P, p ∈ D.primeFactors)
    (rows : ∀ p ∈ P, RowBound V D p N (η/2) t)
    (short : ∀ v ∈ C, (period D v : ℝ) ≤ X)
    (cb : ∀ v ∈ C, 2/N + 1/(period D v:ℝ) ≤ b)
    (hb : 0 ≤ b) (hb' : b ≤ η)
    (load : ∀ p, ((C.filter fun v => p ∈ (period D v).primeFactors).card:ℝ) * b ≤ η/2)
    (long : ∀ v ∈ L, X < (period D v:ℝ))
    (budget : (L.card:ℝ)*(2/N + 1/X) < 1-14*η) :
    ∃ z : ZMod D, (∀ p ∈ P, z ∉ rowHits V D p N t) ∧
      (∀ v ∈ C, z ∉ hits D v N t) ∧ ∀ v ∈ L, z ∉ hits D v N t := by
  let K := P.disjSum C
  let d : ℕ ⊕ ℕ → ℕ := Sum.elim id (period D)
  let E : ℕ ⊕ ℕ → Finset (ZMod D) :=
    Sum.elim (fun p => rowHits V D p N t) (fun v => hits D v N t)
  let cost : ℕ ⊕ ℕ → ℝ := Sum.elim (fun _ => η/2) (fun _ => b)
  have reads : ∀ i ∈ K, Reads (d i) (E i) := by
    rintro (p|v) hi
    · exact reads_row (Nat.mem_primeFactors.mp (pr p (inl_mem_disjSum.mp hi))).2.1 _ _ _
    · exact reads_hits _ _ _
  have big (v p) (hp : p ∈ (period D v).primeFactors) :=
    large p (Nat.primeFactors_mono (period_dvd D v) (NeZero.ne D) hp)
  have sp : Sparse K E (fun i => (d i).primeFactors) cost η := by
    refine ⟨he,he',?_,?_,?_,?_⟩
    · rintro (p|v) hi
      · have pp := Nat.prime_of_mem_primeFactors (pr p (inl_mem_disjSum.mp hi))
        change p.primeFactors.card ≤ 6
        simp [pp.primeFactors]
      · exact six_or_long (period_pos _) hy hxy (big v) (short v (inr_mem_disjSum.mp hi))
    · rintro (p|v) _
      · exact ⟨by change 0 ≤ η/2; linarith, by change η/2 ≤ η; linarith⟩
      · exact ⟨hb,hb'⟩
    · intro p
      have one : (P.filter fun q => p ∈ q.primeFactors).card ≤ 1 := by
        apply card_le_one.mpr
        intro x h y h'
        have eq (z) (hz : z ∈ P.filter fun q => p ∈ q.primeFactors) : p = z := by
          obtain ⟨hz,mem⟩ := mem_filter.mp hz
          rwa [(Nat.prime_of_mem_primeFactors (pr z hz)).primeFactors, mem_singleton] at mem
        exact (eq x h).symm.trans (eq y h')
      rw [sum_filter, sum_disjSum]
      change (∑ x ∈ P, if p ∈ x.primeFactors then η/2 else 0) +
        (∑ x ∈ C, if p ∈ (period D x).primeFactors then b else 0) ≤ η
      rw [← sum_filter (fun x : ℕ => p ∈ x.primeFactors) (fun _ => η/2),
        ← sum_filter (fun x => p ∈ (period D x).primeFactors) (fun _ => b)]
      simp only [sum_const, nsmul_eq_mul]
      have o : ((P.filter fun q => p ∈ q.primeFactors).card:ℝ) ≤ 1 := by exact_mod_cast one
      nlinarith [load p]
    · rintro (p|v) hi
      · exact rows p (inl_mem_disjSum.mp hi) reads
      · exact (fresh_hits reads hn v t (dvd_refl _)).mono (cb v (inr_mem_disjSum.mp hi))
  have fresh (v) (hv : v ∈ L) :
      0 ≤ 2/N + 1/X ∧ ∃ Q : Finset ℕ, Q.card ≤ 7 ∧
        Fresh K E (fun i => (d i).primeFactors) Q (hits D v N t) (2/N + 1/X) := by
    have hd := period_pos (D := D) v
    obtain ⟨Q,hq,hcard,hX⟩ := expose_long hd hy hxy (big v) (long v hv)
    refine ⟨by positivity,Q,hcard,?_⟩
    have f := fresh_hits reads hn v t (part_dvd hd hq)
    rw [part_primes hd hq] at f
    exact f.mono (add_le_add_right (one_div_le_one_div_of_le hx hX.le) _)
  obtain ⟨z,hz,hl⟩ := sp.escape L (fun v => hits D v N t) (fun _ => 2/N + 1/X)
    fresh (by simpa only [sum_const, nsmul_eq_mul] using budget)
  exact ⟨z, fun p hp => mem_avoid.mp hz (.inl p) (inl_mem_disjSum.mpr hp),
    fun v hv => mem_avoid.mp hz (.inr v) (inr_mem_disjSum.mpr hv), hl⟩

end
end Height.Work1
