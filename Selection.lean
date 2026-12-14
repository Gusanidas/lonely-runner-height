module

public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
Finite counting for §§3–4 of three_speed.md. Samples are labelled tuples.
Only the final image in ℕ forgets multiplicity. The realization predicate
can range over infinitely many times. No probability space is needed.
-/

namespace LonelyRunner.FirstFailure.ThreeSpeed

open Finset

/-- At most one point per bin can fail to have a different partner.
Projecting the ordered collisions onto their first entry suffices. -/
theorem collision_count {α β : Type*} [DecidableEq β]
    (s : Finset α) (bin : α → β) :
    s.card ≤ (s.image bin).card +
      (s.offDiag.filter fun z => bin z.1 = bin z.2).card := by
  classical
  let pairs := s.offDiag.filter fun z => bin z.1 = bin z.2
  let lonely := s \ pairs.image Prod.fst
  have inj : Set.InjOn bin lonely := by
    intro x hx y hy eq
    by_contra hxy
    have hx' := mem_sdiff.mp hx
    have hy' := mem_sdiff.mp hy
    have hp : (x,y) ∈ pairs := mem_filter.mpr
      ⟨mem_offDiag.mpr ⟨hx'.1, hy'.1, hxy⟩, eq⟩
    exact hx'.2 (mem_image.mpr ⟨(x,y), hp, rfl⟩)
  have hl : lonely.card ≤ (s.image bin).card := by
    rw [← card_image_iff.mpr inj]
    exact card_le_card (image_mono bin sdiff_subset)
  have hs : s ⊆ lonely ∪ pairs.image Prod.fst := by
    intro x hx
    by_cases h : x ∈ pairs.image Prod.fst
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, h⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add hl card_image_le))

/-- Explicit per-pivot budget in effective_height.md, with L = A p. -/
theorem pivot_supply {α β : Type*} [DecidableEq β]
    (s : Finset α) (bin : α → β) {L : ℕ}
    (vectors : 40 * L ≤ s.card) (bins : (s.image bin).card ≤ 17 * L) :
    23 * L ≤ (s.offDiag.filter fun z => bin z.1 = bin z.2).card := by
  have := collision_count s bin
  omega

/-- Sum collisions over pivots. The sample label contains the pivot and
both full input labels, so different pairs giving the same test frequency
still count separately. The row size may depend on the pivot. -/
theorem labelled_supply {ι α β Ω : Type*} [DecidableEq β]
    (pivots : Finset ι) (row : ι → Finset α) (bin : ι → α → β)
    (label : (Σ _i : ι, α × α) → Ω) (distinct : Function.Injective label)
    (hit : Finset Ω) {L : ℕ}
    (vectors : ∀ i ∈ pivots, 40*L ≤ (row i).card)
    (bins : ∀ i ∈ pivots, ((row i).image (bin i)).card ≤ 17*L)
    (useful : ∀ i ∈ pivots, ∀ x ∈ row i, ∀ y ∈ row i, x ≠ y →
       bin i x = bin i y → label ⟨i, x, y⟩ ∈ hit) :
    pivots.card * (23*L) ≤ hit.card := by
  let pairs (i : ι) := (row i).offDiag.filter fun z => bin i z.1 = bin i z.2
  calc
    _ = ∑ _i ∈ pivots, 23*L := by simp
    _ ≤ ∑ i ∈ pivots, (pairs i).card :=
        sum_le_sum fun i hi => pivot_supply _ _ (vectors i hi) (bins i hi)
    _ = (pivots.sigma pairs).card := (card_sigma _ _).symm
    _ ≤ hit.card := by
      apply card_le_card_of_injOn label _ distinct.injOn
      rintro ⟨i, x, y⟩ h
      obtain ⟨hi, hp⟩ := mem_sigma.mp h
      obtain ⟨hxy, heq⟩ := mem_filter.mp hp
      obtain ⟨hx, hy, hne⟩ := mem_offDiag.mp hxy
      exact useful i hi x hx y hy hne heq

/-- Count all B-tuples missing one record by mapping functions into the
complement back to the full alphabet. Union bound over realizable records. -/
theorem hit_all {ρ Ω : Type*} [Fintype Ω] (records : Finset ρ)
    (hit : ρ → Finset Ω) {K B : ℕ}
    (supply : ∀ r ∈ records, K ≤ (hit r).card)
    (budget : records.card * (Fintype.card Ω - K) ^ B < Fintype.card Ω ^ B) :
    ∃ f : Fin B → Ω, ∀ r ∈ records, ∃ i, f i ∈ hit r := by
  classical
  let miss (r : ρ) := (univ : Finset Ω) \ hit r
  let bad (r : ρ) : Finset (Fin B → Ω) :=
    (univ : Finset (Fin B → ↥(miss r))).image (fun g i => (g i).val)
  have small : ∀ r ∈ records, (bad r).card ≤ (Fintype.card Ω - K) ^ B := by
    intro r hr
    refine card_image_le.trans ?_
    rw [card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    unfold miss
    rw [card_sdiff_of_subset (subset_univ _), card_univ]
    exact Nat.pow_le_pow_left (Nat.sub_le_sub_left (supply r hr) _) _
  have lt : (records.biUnion bad).card < (univ : Finset (Fin B → Ω)).card := by
    rw [card_univ, Fintype.card_fun, Fintype.card_fin]
    exact (card_biUnion_le_card_mul records bad _ small).trans_lt budget
  obtain ⟨f, _, hf⟩ := exists_mem_notMem_of_card_lt_card lt
  refine ⟨f, fun r hr => ?_⟩
  by_contra h
  have missing : ∀ i, f i ∈ miss r :=
    fun i => mem_sdiff.mpr ⟨mem_univ _, fun hi => h ⟨i, hi⟩⟩
  let g : Fin B → ↥(miss r) := fun i => ⟨f i, missing i⟩
  exact hf (mem_biUnion.mpr ⟨r, hr, mem_image.mpr ⟨g, mem_univ _, rfl⟩⟩)

/-- Convert a real exponential estimate to the strict finite count.
The assumption R < exp (B * a) also handles an empty record set. -/
theorem exp_budget {M K B R : ℕ} {a : ℝ}
    (pos : 0 < M) (fraction : a * M ≤ (K : ℝ))
    (budget : (R : ℝ) < Real.exp (B * a)) :
    R * (M - K) ^ B < M ^ B := by
  have hm : (0 : ℝ) < M := by exact_mod_cast pos
  have miss : ((M - K : ℕ) : ℝ) ≤ M * Real.exp (-a) := by
    rcases le_total K M with h | h
    · rw [Nat.cast_sub h]
      have := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-a)) hm.le
      nlinarith
    · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero]
      positivity
  have h : (R : ℝ) * ((M - K : ℕ) : ℝ) ^ B < (M : ℝ) ^ B := by
    calc
      _ ≤ (R : ℝ) * (M * Real.exp (-a)) ^ B :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) miss B) (by positivity)
      _ < Real.exp (B * a) * (M * Real.exp (-a)) ^ B :=
          mul_lt_mul_of_pos_right budget (by positivity)
      _ = (M : ℝ) ^ B := by
          rw [mul_pow, ← Real.exp_nat_mul, mul_neg, Real.exp_neg]
          field_simp
  exact_mod_cast h

/-- A budget of at least (D+1) p log(2l) / a samples suffices at hit
fraction a when log of the record count is bounded by D p log(2l).
Here a already includes the factor p² / l³. -/
theorem log_budget {M K R B : ℕ} {a D p l : ℝ}
    (pos : 0 < M) (hp : 0 < p) (hl : 1 ≤ l) (ha : 0 < a)
    (fraction : a * M ≤ (K : ℝ))
    (records : (R : ℝ) ≤ Real.exp (D * p * Real.log (2*l)))
    (samples : (D + 1) * p * Real.log (2*l) / a ≤ (B : ℝ)) :
    R * (M - K) ^ B < M ^ B := by
  apply exp_budget pos fraction
  apply records.trans_lt
  apply Real.exp_lt_exp.mpr
  have hlog := Real.log_pos (show 1 < 2*l by linarith)
  linarith [(div_le_iff₀ ha).mp samples, mul_pos hp hlog]

/-- Transfer hits of finitely many records to a single finite set of
positive tests. Use realizes r t for violations passing the initial tests.
All selected frequencies come from the tuple map, even if it has zeros
or different tuples give the same frequency. -/
theorem select_tests {ρ Ω : Type*} [Fintype Ω] (records : Finset ρ)
    (hit : ρ → Finset Ω) (w : Ω → ℕ) (realizes : ρ → ℝ → Prop)
    {ε : ℝ} {K B : ℕ}
    (supply : ∀ r ∈ records, K ≤ (hit r).card)
    (budget : records.card * (Fintype.card Ω - K) ^ B < Fintype.card Ω ^ B)
    (excludes : ∀ r ∈ records, ∀ t, realizes r t → ∀ z ∈ hit r,
      0 < w z ∧ ∃ m : ℤ, |(w z : ℝ) * t - m| < ε) :
    ∃ tests : Finset ℕ, tests.card ≤ B ∧
      (∀ v ∈ tests, 0 < v ∧ ∃ r ∈ records, ∃ z ∈ hit r, w z = v) ∧
      ∀ r ∈ records, ∀ t, realizes r t →
        ∃ v ∈ tests, ∃ m : ℤ, |(v : ℝ) * t - m| < ε := by
  obtain ⟨f, hf⟩ := hit_all records hit supply budget
  classical
  let active (v : ℕ) := ∃ r ∈ records, ∃ z ∈ hit r, w z = v
  let tests := ((univ.image (fun i => w (f i))).erase 0).filter active
  refine ⟨tests, ?_, ?_, ?_⟩
  · exact (card_filter_le ..).trans ((card_erase_le ..).trans (card_image_le.trans (by simp)))
  · intro v hv
    obtain ⟨hv', ha⟩ := mem_filter.mp hv
    exact ⟨Nat.pos_of_ne_zero (mem_erase.mp hv').1, ha⟩
  · intro r hr t ht
    obtain ⟨i, hi⟩ := hf r hr
    obtain ⟨hpos, hclose⟩ := excludes r hr t ht (f i) hi
    exact ⟨w (f i), mem_filter.mpr ⟨mem_erase.mpr ⟨hpos.ne',
      mem_image.mpr ⟨i, mem_univ _, rfl⟩⟩, r, hr, f i, hi, rfl⟩, hclose⟩

/-! ### The signed-error records in §4 -/

/-- Use floor cells instead of nearest-integer cells. The diameter is
the same, and this handles both endpoints of [-p,p] without a tie rule. -/
abbrev Record (l r A p : ℕ) :=
  Fin r → Fin l × ↥(Icc (-(32 * A * p : ℤ)) (32 * A * p))

variable {l r A p : ℕ}

theorem record_count (records : Finset (Record l r A p)) :
    records.card ≤ (l * (64*A*p + 1)) ^ r := by
  refine (card_le_univ records).trans ?_
  unfold Record
  rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_coe, Int.card_Icc]
  apply Nat.pow_le_pow_left
  apply Nat.mul_le_mul_left
  rw [show 32 * (A:ℤ) * p + 1 - -(32 * A * p) = ↑(64*A*p + 1 : ℕ) by push_cast; ring]
  simp

def encodes (c : Record l r A p) (u : Fin l → ℕ) (N t : ℝ) (m : Fin r → ℤ) : Prop :=
  ∀ j, ⌊32 * (A:ℝ) * (N * (u (c j).1 * t - m j))⌋ = (c j).2.val

theorem encode {u : Fin l → ℕ} {N t : ℝ} (idx : Fin r → Fin l) (m : Fin r → ℤ)
    (near : ∀ j, |N * (u (idx j) * t - m j)| ≤ (p:ℝ)) (A : ℕ) :
    ∃ c : Record l r A p, (∀ j, (c j).1 = idx j) ∧ encodes c u N t m := by
  let y (j : Fin r) := 32 * (A:ℝ) * (N * (u (idx j) * t - m j))
  have hy (j : Fin r) : ⌊y j⌋ ∈ Icc (-(32 * A * p : ℤ)) (32 * A * p) := by
    have h := abs_le.mp (near j)
    have hA : 0 ≤ 32 * (A:ℝ) := by positivity
    apply mem_Icc.mpr
    constructor
    · apply Int.le_floor.mpr
      push_cast
      unfold y
      simpa only [mul_neg] using mul_le_mul_of_nonneg_left h.1 hA
    · have hu : y j ≤ ((32 * A * p : ℤ) : ℝ) := by
        push_cast
        exact mul_le_mul_of_nonneg_left h.2 hA
      simpa only [Int.floor_intCast] using Int.floor_le_floor hu
  exact ⟨fun j => (idx j, ⟨⌊y j⌋, hy j⟩), fun _ => rfl, fun _ => rfl⟩

/-- The lift from a single error cell to a single coefficient. -/
private theorem cell_bound {x y : ℝ} {a : ℤ}
    (ha : |a| ≤ (A:ℤ)) (h : ⌊32 * (A:ℝ) * x⌋ = ⌊32 * (A:ℝ) * y⌋) :
    |(a:ℝ)*x - a*y| ≤ 1/32 := by
  have h₁ := Int.floor_le (32*(A:ℝ)*x)
  have h₂ := Int.lt_floor_add_one (32*(A:ℝ)*x)
  rw [h] at h₁ h₂
  have h₃ := Int.floor_le (32*(A:ℝ)*y)
  have h₄ := Int.lt_floor_add_one (32*(A:ℝ)*y)
  have hxy : |(A:ℝ)*(x-y)| ≤ 1/32 := by
    rw [abs_le]
    constructor <;> linarith
  rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg A)] at hxy
  rw [← mul_sub, abs_mul]
  exact (mul_le_mul_of_nonneg_right (show |(a:ℝ)| ≤ A by exact_mod_cast ha)
    (abs_nonneg _)).trans hxy

/-- Any nonzero signed frequency with a nearby integer gives a positive test. -/
private theorem positive_test {w m : ℤ} {t ε : ℝ} (hw : w ≠ 0)
    (h : |(w:ℝ) * t - m| < ε) :
    0 < w.natAbs ∧ ∃ z : ℤ, |(w.natAbs:ℝ) * t - z| < ε := by
  refine ⟨Int.natAbs_pos.mpr hw, ?_⟩
  have habs : (w.natAbs:ℝ) = |(w:ℝ)| := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  rw [habs]
  rcases le_total 0 (w:ℝ) with hpos | hneg
  · exact ⟨m, by rwa [abs_of_nonneg hpos]⟩
  · refine ⟨-m, ?_⟩
    rw [abs_of_nonpos hneg, Int.cast_neg, neg_mul, neg_sub_neg, abs_sub_comm]
    exact h

/-- The three slots may repeat. Only the integer representatives change
between realizations. The single positive frequency is fixed. -/
theorem transfer_record {c : Record l r A p} {u : Fin l → ℕ} {N t t' : ℝ}
    {m m' : Fin r → ℤ} (hN : 0 < N) (h : encodes c u N t m)
    (h' : encodes c u N t' m') (slot : Fin 3 → Fin r) (a : Fin 3 → ℤ)
    (bound : ∀ i, |a i| ≤ (A:ℤ)) {w : ℤ}
    (freq : w = ∑ i, a i * (u (c (slot i)).1 : ℤ)) (hw : w ≠ 0)
    (close : |∑ i, (a i : ℝ) * (N * (u (c (slot i)).1 * t - m (slot i)))| < 1/4) :
    0 < w.natAbs ∧ ∃ z : ℤ, |(w.natAbs:ℝ) * t' - z| < 1/N := by
  let f (s : ℝ) (b : Fin r → ℤ) (i : Fin 3) :=
    (a i : ℝ) * (N * (u (c (slot i)).1 * s - b (slot i)))
  have drift : |(∑ i, f t' m' i) - ∑ i, f t m i| ≤ 3/32 := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have step : ∀ i ∈ (univ : Finset (Fin 3)), |f t' m' i - f t m i| ≤ 1/32 :=
      fun i _ => cell_bound (bound i) ((h' (slot i)).trans (h (slot i)).symm)
    exact (sum_le_sum step).trans (by norm_num)
  have total : |∑ i, f t' m' i| < 1 := by
    change |∑ i, f t m i| < 1/4 at close
    rw [abs_lt] at close ⊢
    rw [abs_le] at drift
    constructor <;> linarith
  let z : ℤ := ∑ i, a i * m' (slot i)
  have iden : (∑ i, f t' m' i) = N * ((w:ℝ) * t' - (z:ℝ)) := by
    rw [freq]
    unfold z f
    push_cast
    rw [sum_mul, ← sum_sub_distrib, mul_sum]
    apply sum_congr rfl
    intro i _
    ring
  rw [iden, abs_mul, abs_of_pos hN, mul_comm] at total
  exact positive_test (m := z) hw ((lt_div_iff₀ hN).mpr total)

/-- Signed three-term sums before passing to positive test speeds. -/
def combination (v : Fin l → ℕ) (j : Fin 3 → Fin l) (a : Fin 3 → ℤ) : ℤ :=
  ∑ i, a i * (v (j i) : ℤ)

/-- The witness is at one realization of the record. The tuple label
remains separate from its signed frequency for the sampling count. -/
def witness (c : Record l r A p) (v : Fin l → ℕ) (N : ℝ) (w : ℤ) : Prop :=
  w ≠ 0 ∧ ∃ (t : ℝ) (m : Fin r → ℤ) (j : Fin 3 → Fin r) (a : Fin 3 → ℤ),
    encodes c v N t m ∧ (∀ i, |a i| ≤ (A : ℤ)) ∧
    w = combination v (fun i => (c (j i)).1) a ∧
    |∑ i, (a i : ℝ) * (N * (v (c (j i)).1 * t - m (j i)))| < 1/4

/-- Count the records in exponential form using the one-slot bound
l(64Ap+1) ≤ (2l)^D. -/
theorem record_exp (records : Finset (Record l r A p)) {D : ℕ}
    (hl : 0 < l) (hr : r ≤ p) (size : l * (64*A*p + 1) ≤ (2*l)^D) :
    (records.card : ℝ) ≤ Real.exp (D * (p:ℝ) * Real.log (2*l)) := by
  have bound : records.card ≤ (2*l)^(D*p) := by
    refine (record_count records).trans ((Nat.pow_le_pow_left size r).trans ?_)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ hr)
  have hl' : (0:ℝ) < l := by exact_mod_cast hl
  rw [← Nat.cast_mul, Real.exp_nat_mul, Real.exp_log (by positivity)]
  exact_mod_cast bound

/-- The selection conclusion for specified records. At each record the
only combinatorial hypothesis is a count of labelled witnesses. The
output list is independent of time and uses positive three-speed tests.
In the application α = a p²/l³, so the budget scales as l³ log(2l)/p. -/
theorem uniform_tests {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (records : Finset (Record l r A p)) (v : Fin l → ℕ) (w : Ω → ℤ)
    (hit : Record l r A p → Finset Ω) {N α : ℝ} {B D : ℕ}
    (hN : 0 < N) (hl : 0 < l) (hp : 0 < p) (hr : r ≤ p) (ha : 0 < α)
    (size : l * (64*A*p + 1) ≤ (2*l)^D)
    (samples : ((D:ℝ) + 1) * p * Real.log (2*l) / α ≤ (B:ℝ))
    (supply : ∀ c ∈ records, α * Fintype.card Ω ≤ ((hit c).card:ℝ))
    (sound : ∀ c ∈ records, ∀ z ∈ hit c, witness c v N (w z)) :
    ∃ tests : Finset ℕ, tests.card ≤ B ∧
      (∀ x ∈ tests, 0 < x ∧ ∃ (idx : Fin 3 → Fin l) (a : Fin 3 → ℤ),
        (∀ i, |a i| ≤ (A:ℤ)) ∧ (combination v idx a).natAbs = x) ∧
      ∀ c ∈ records, ∀ t m, encodes c v N t m →
        ∃ x ∈ tests, ∃ b : ℤ, |(x:ℝ)*t - b| < 1/N := by
  classical
  let K := ⌈α * Fintype.card Ω⌉₊
  have hk : ∀ c ∈ records, K ≤ (hit c).card :=
    fun c hc => Nat.ceil_le.mpr (supply c hc)
  have budget := log_budget (M := Fintype.card Ω) (K := K) Fintype.card_pos (by exact_mod_cast hp : (0:ℝ) < p)
    (by exact_mod_cast (show 1 ≤ l by omega) : (1:ℝ) ≤ l) ha (Nat.le_ceil _)
    (record_exp records hl hr size) samples
  let realizes (c : Record l r A p) (t : ℝ) := ∃ m, encodes c v N t m
  have excludes : ∀ c ∈ records, ∀ t, realizes c t → ∀ z ∈ hit c,
      0 < (w z).natAbs ∧ ∃ b : ℤ, |((w z).natAbs : ℝ) * t - b| < 1/N := by
    rintro c hc t ⟨m, hm⟩ z hz
    obtain ⟨hw, _, _, j, a, h, ha', he, hclose⟩ := sound c hc z hz
    exact transfer_record hN h hm j a ha' he hw hclose
  obtain ⟨s, hs, hspos, covered⟩ :=
    select_tests records hit (fun z => (w z).natAbs) realizes hk budget excludes
  refine ⟨s, hs, ?_, fun c hc t m ht => covered c hc t ⟨m, ht⟩⟩
  intro x hx
  obtain ⟨hxpos, c, hc, z, hz, eq⟩ := hspos x hx
  obtain ⟨_, _, _, j, a, _, ha', he, _⟩ := sound c hc z hz
  exact ⟨hxpos, fun i => (c (j i)).1, a, ha', by rw [← he]; exact eq⟩

#print axioms record_exp
#print axioms uniform_tests
#print axioms record_count
#print axioms encode
#print axioms transfer_record
#print axioms collision_count
#print axioms log_budget
#print axioms select_tests
#print axioms labelled_supply
#print axioms pivot_supply
#print axioms hit_all
#print axioms exp_budget

end LonelyRunner.FirstFailure.ThreeSpeed
