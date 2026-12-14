module

public import Height.Task1.Period
public import PrimeRow

@[expose] public section

/-! One choice of positive auxiliary tests for all rows and all future
times. The conditional estimates are uniform over disjoint families. -/
namespace Height.Work1
open Finset LonelyRunner.FirstFailure.ThreeSpeed
noncomputable section

def row (V : Speeds) (D p : ℕ) := V.filter fun v => period D v = p
def rowHits (V : Speeds) (D : ℕ) [NeZero D] (p : ℕ) (N t : ℝ) :=
  (row V D p).biUnion fun v => hits D v N t

variable {V : Speeds} {D : ℕ} [NeZero D] {p : ℕ} {N t δ : ℝ}

omit [NeZero D] in
@[simp] lemma mem_row {v : ℕ} : v ∈ row V D p ↔ v ∈ V ∧ period D v = p :=
  mem_filter

lemma reads_row (hd : p ∣ D) (V : Speeds) (N t : ℝ) : Reads p (rowHits V D p N t) := by
  refine ⟨hd, ?_⟩
  intro z w he
  simp only [rowHits, mem_biUnion, mem_hits]
  apply exists_congr
  intro v
  apply and_congr_right
  intro hv
  exact hit_mod (by rwa [(mem_row.mp hv).2])

def RowBound (V : Speeds) (D : ℕ) [NeZero D] (p : ℕ) (N δ t : ℝ) : Prop :=
  ∀ {ι : Type} {K : Finset ι} {E : ι → Finset (ZMod D)} {d : ι → ℕ},
    (∀ i ∈ K, Reads (d i) (E i)) →
      Fresh K E (fun i => (d i).primeFactors) p.primeFactors (rowHits V D p N t) δ

private lemma untested_row (hn : 0 < N) {b : ℝ}
    (point : ∀ n : ℕ, (n:ℝ) ≤ (2/N + 1/p)*p → (n:ℝ) ≤ b*p)
    (small : ((row V D p).card:ℝ)*b ≤ δ) : RowBound V D p N δ t := by
  intro ι K E d reads A ha dis
  have single (v : ℕ) (hv : v ∈ row V D p) :
      ((avoid E A ∩ hits D v N t).card:ℝ) ≤ b*(avoid E A).card :=
    fresh_hits_of_bound reads hn v t (dvd_of_eq (mem_row.mp hv).2.symm) point A ha dis
  calc
    _ ≤ ∑ v ∈ row V D p, ((avoid E A ∩ hits D v N t).card:ℝ) := by
      apply card_cover
      intro z hz
      obtain ⟨g,r⟩ := mem_inter.mp hz
      obtain ⟨v,hv,h⟩ := mem_biUnion.mp r
      exact ⟨v,hv,mem_inter.mpr ⟨g,h⟩⟩
    _ ≤ _ := by
      have h := sum_le_card_nsmul _ _ _ single
      rw [nsmul_eq_mul, ← mul_assoc] at h
      exact h.trans (mul_le_mul_of_nonneg_right small (Nat.cast_nonneg _))

theorem budget_pos (hδ : 0 < δ) : 0 < budgetConstant δ := by
  unfold budgetConstant
  positivity

/-- The sparse and high-period cases require no tests. In the dense case
the same list works for every passing time, including all natural lifts. -/
theorem row_tests (hv : Positive V) (hn : 0 < N) (hδ : 0 < δ) (hd' : δ < 1)
    (hp : ⌈12/δ⌉₊ ≤ p) (hd : p ∣ D) (load : 4*((row V D p).card:ℝ)/N ≤ δ) :
    ∃ U : Speeds, Positive U ∧
      (U.card:ℝ) ≤ budgetConstant δ *
        (((row V D p).card:ℝ)^3/p * Real.log (2*(row V D p).card)) ∧
      ∀ t, Pass U N t → RowBound V D p N δ t := by
  classical
  let W := row V D p
  have hpp := Nat.pos_of_dvd_of_pos hd (NeZero.pos _)
  have hpr : (0:ℝ) < p := by exact_mod_cast hpp
  have hb : 0 ≤ budgetConstant δ * ((W.card:ℝ)^3/p * Real.log (2*W.card)) := by
    have := budget_pos hδ
    rcases W.eq_empty_or_nonempty with hw | hw
    · simp [hw]
    have hw' : (1:ℝ) ≤ W.card := by exact_mod_cast card_pos.mpr hw
    have := Real.log_nonneg (by linarith : (1:ℝ) ≤ 2*W.card)
    positivity
  by_cases lt : 2*(p:ℝ) < N
  · by_cases dense : δ*p ≤ (W.card:ℝ)
    · let v := W.orderEmbOfFin rfl
      have mem (i : Fin W.card) : v i ∈ row V D p := orderEmbOfFin_mem ..
      have per (i) := (mem_row.mp (mem i)).2
      have eq (i) : p * v i = D * slope D (v i) := by rw [← per i, period_mul]
      have unit (i) : p.Coprime (slope D (v i)) := by rw [← per i]; exact unit_slope _
      obtain ⟨U,cost,form,good⟩ := prime_row_tests hδ hd' hp lt (NeZero.pos D)
        v (fun i => slope D (v i)) (fun i => hv _ (mem_row.mp (mem i)).1)
        v.injective eq unit dense
      refine ⟨U,fun x hx => (form x hx).1,cost,?_⟩
      intro t pass ι K E d reads
      apply fresh_of_residues reads hpp hd _ (good t pass).le
      intro z hz
      obtain ⟨w, hw, hit⟩ := mem_biUnion.mp hz
      have hw' : w ∈ Set.range v := by rw [show Set.range v = W by simp [v]]; exact hw
      obtain ⟨i,rfl⟩ := hw'
      obtain ⟨a,ha⟩ := mem_hits.mp hit
      exact mem_filter.mpr ⟨mem_univ _,z.val,i,a,rfl,ha⟩
    · refine ⟨∅,by simp [Positive],by simpa only [card_empty, Nat.cast_zero] using hb,?_⟩
      intro t _
      apply untested_row (b := 1/p) hn
      · intro n hn'
        have h : (2/N + 1/(p:ℝ))*p < 2 := by field_simp; linarith
        have h2 : n < 2 := by exact_mod_cast hn'.trans_lt h
        rw [one_div_mul_cancel hpr.ne']
        exact_mod_cast Nat.le_of_lt_succ h2
      · rw [mul_one_div, div_le_iff₀ hpr]
        exact le_of_not_ge dense
  · refine ⟨∅,by simp [Positive],by simpa only [card_empty, Nat.cast_zero] using hb,?_⟩
    intro t _
    apply untested_row (b := 2/N + 1/p) hn (fun _ h => h)
    have h : 1/(p:ℝ) ≤ 2/N := by field_simp; linarith
    calc
      _ ≤ ((row V D p).card:ℝ)*(2/N + 2/N) := by gcongr
      _ = 4*((row V D p).card:ℝ)/N := by ring
      _ ≤ _ := load

/-- Choose all the lists before using the smaller-tuple witness. The
logarithm occurs just once in the total cost. -/
theorem simultaneous_tests (hv : Positive V) (hn : 0 < N) (hδ : 0 < δ) (hd' : δ < 1)
    (P : Finset ℕ) (hp : ∀ p ∈ P, ⌈12/δ⌉₊ ≤ p) (hd : ∀ p ∈ P, p ∣ D)
    {m s : ℝ} (hm : 0 ≤ m) (hs : 1 ≤ s)
    (load : ∀ p ∈ P, ((row V D p).card:ℝ) ≤ m)
    (size : ∀ p ∈ P, ((row V D p).card:ℝ) ≤ s)
    (small : 4*m/N ≤ δ) (recip : ∑ p ∈ P, 1/(p:ℝ) ≤ 24) :
    ∃ U : Speeds, Positive U ∧
      (U.card:ℝ) ≤ 24 * budgetConstant δ * m^3 * Real.log (2*s) ∧
      ∀ t, Pass U N t → ∀ p ∈ P, RowBound V D p N δ t := by
  have pick (p) (h : p ∈ P) := row_tests hv hn hδ hd' (hp p h) (hd p h)
    (le_trans (by gcongr; exact load p h) small)
  choose! U pos cost good using pick
  refine ⟨P.biUnion U, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨p,hp',hx'⟩ := mem_biUnion.mp hx
    exact pos p hp' x hx'
  · have hb := budget_pos hδ
    have hl := Real.log_nonneg (by linarith : 1 ≤ 2*s)
    calc
      _ ≤ ∑ p ∈ P, ((U p).card:ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ p ∈ P, budgetConstant δ * m^3 * Real.log (2*s) * (1/(p:ℝ)) := by
        apply sum_le_sum
        intro p h
        refine (cost p h).trans ?_
        rw [show budgetConstant δ * m^3 * Real.log (2*s) * (1/(p:ℝ)) =
            budgetConstant δ * (m^3/p * Real.log (2*s)) by ring]
        rcases (row V D p).eq_empty_or_nonempty with he | he
        · rw [he,card_empty,Nat.cast_zero,zero_pow (by decide : 3 ≠ 0),zero_div,
            zero_mul,mul_zero]
          positivity
        have hpos : (0:ℝ) < (row V D p).card := by exact_mod_cast card_pos.mpr he
        have h1 := load p h
        have h2 := size p h
        gcongr
        exact Real.log_nonneg (by have : (1:ℝ) ≤ (row V D p).card := by exact_mod_cast card_pos.mpr he
                                  linarith)
      _ ≤ _ := by
        rw [← mul_sum]
        linarith only [mul_le_mul_of_nonneg_left recip
          (show 0 ≤ budgetConstant δ * m^3 * Real.log (2*s) by positivity)]
  · intro t pass p h
    exact good p h t (fun x hx => pass x (mem_biUnion.mpr ⟨p,h,hx⟩))

end
end Height.Work1
