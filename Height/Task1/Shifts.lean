module

public import Height.Task1.Conditioning
public import Mathlib.Data.ZMod.QuotientRing
public import Mathlib.Data.Nat.GCD.BigOperators
public import Mathlib.Data.Int.Interval

@[expose] public section

/-! Uniform counts on the CRT coordinates of a shift. We use ZMod D as
a presentation of the product, so simultaneous changes of coordinates
can be made by translation. -/
namespace Height.Work1
open Finset
noncomputable section

variable {D : ℕ} [NeZero D]

abbrev Coordinates (D : ℕ) :=
  (p : D.primeFactors) → ZMod ((p : ℕ) ^ D.factorization p)

def crt (D : ℕ) [NeZero D] : ZMod D ≃+* Coordinates D :=
  ZMod.equivPi D (NeZero.ne _)

theorem crt_apply (z : ZMod D) (p : D.primeFactors) :
    crt D z p = (z.val : ZMod ((p : ℕ) ^ D.factorization p)) := by
  simpa using congrFun (map_natCast (crt D) z.val) p

def Reads (d : ℕ) (E : Finset (ZMod D)) : Prop :=
  d ∣ D ∧ ∀ z w : ZMod D, z.val ≡ w.val [MOD d] → (z ∈ E ↔ w ∈ E)

lemma shift_mod (z : ZMod D) (a : ℕ) {d : ℕ} (hd : d ∣ D) :
    (z + (a : ZMod D)).val ≡ z.val + a [MOD d] := by
  apply Nat.ModEq.of_dvd hd
  rw [← ZMod.natCast_eq_natCast_iff]
  simp

/-- Count translates in both orders, retaining every point of the
conditioning set G. Even when the step has order larger than B, only
the first B translates are needed. -/
lemma translated_count {G E : Finset (ZMod D)} {B a : ℕ} {b : ℝ}
    (hp : 0 < B) (stable : ∀ (z : ZMod D) (i : ℕ), z + ↑(a*i) ∈ G ↔ z ∈ G)
    (bound : ∀ z : ZMod D,
      (((range B).filter fun i => z + ↑(a*i) ∈ E).card : ℝ) ≤ b * B) :
    ((G ∩ E).card : ℝ) ≤ b * G.card := by
  let f (z : ZMod D) (i : ℕ) : ℝ := if z + ↑(a*i) ∈ E then 1 else 0
  have eq (i : ℕ) : ∑ z ∈ G, f z i = ((G ∩ E).card : ℝ) := by
    have aux : ∑ z ∈ G, f z i = ∑ z ∈ G, if z ∈ E then (1:ℝ) else 0 := by
      refine sum_bij (fun z _ => z + ↑(a*i)) (fun z hz => (stable z i).2 hz)
        (fun _ _ _ _ h => add_right_cancel h) ?_ (fun _ _ => rfl)
      intro z hz
      exact ⟨z - ↑(a*i), (stable _ i).mp (by simpa using hz), sub_add_cancel ..⟩
    rw [aux, sum_boole, filter_mem_eq_inter]
  apply le_of_mul_le_mul_left _ (Nat.cast_pos (α := ℝ) |>.mpr hp)
  calc
    _ = ∑ i ∈ range B, ∑ z ∈ G, f z i := by simp_rw [eq]; simp
    _ = ∑ z ∈ G, ∑ i ∈ range B, f z i := sum_comm
    _ ≤ ∑ _z ∈ G, b * B := by
      apply sum_le_sum
      intro z _
      simpa only [f, sum_boole] using bound z
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

variable {ι : Type*} {K : Finset ι} {E : ι → Finset (ZMod D)} {d : ι → ℕ}

/-- Multiplying the step by the product of the periods of disjoint
conditions fixes their residues and permutes the exposed grid. -/
lemma fresh_of_grid (reads : ∀ i ∈ K, Reads (d i) (E i))
    {B : ℕ} (hp : 0 < B) (u : ℕ) {F : Finset (ZMod D)} {b : ℝ}
    (grid : ∀ A : ℕ, B.Coprime A → ∀ z : ZMod D,
      (((range B).filter fun i => z + ↑(u*A*i) ∈ F).card : ℝ) ≤ b * B) :
    Fresh K E (fun i => (d i).primeFactors) B.primeFactors F b := by
  intro C hc dis
  let A := ∏ i ∈ C, d i
  have co : B.Coprime A := by
    apply Nat.coprime_prod_right_iff.mpr
    intro i hi
    have pos := Nat.pos_of_dvd_of_pos (reads i (hc hi)).1 (NeZero.pos D)
    exact ((Nat.disjoint_primeFactors pos.ne' hp.ne').mp (dis i hi)).symm
  apply translated_count hp _ (grid A co)
  intro z j
  simp only [mem_avoid]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  have H := reads i (hc hi)
  have dv : d i ∣ u * A * j := dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (dvd_prod_of_mem d hi) _) _
  exact not_congr (H.2 _ _ ((shift_mod z _ H.1).trans (Nat.add_modEq_left_iff.mpr dv)))

/-- A full row can be charged just once, by the number of blocked residues. -/
lemma fresh_of_residues (reads : ∀ i ∈ K, Reads (d i) (E i))
    {p : ℕ} (hp : 0 < p) (hd : p ∣ D) {F : Finset (ZMod D)} {b : ℝ}
    (R : Finset (Fin p)) (bound : (R.card : ℝ) ≤ b * p)
    (hit : ∀ z ∈ F, (⟨z.val % p, Nat.mod_lt _ hp⟩ : Fin p) ∈ R) :
    Fresh K E (fun i => (d i).primeFactors) p.primeFactors F b := by
  apply fresh_of_grid reads hp 1
  intro A ha z
  simp only [one_mul]
  refine le_trans (Nat.cast_le.mpr (card_le_card_of_injOn
    (fun i => (⟨(z + ↑(A*i)).val % p, Nat.mod_lt _ hp⟩ : Fin p)) ?_ ?_)) bound
  · exact fun i hi => hit _ (mem_filter.mp hi).2
  intro i hi j hj e
  have h : (z + ↑(A*i)).val ≡ (z + ↑(A*j)).val [MOD p] := congrArg Fin.val e
  have h' := (shift_mod z _ hd).symm.trans (h.trans (shift_mod z _ hd))
  have ee : i ≡ j [MOD p] := Nat.ModEq.cancel_left_of_coprime ha
    (Nat.ModEq.add_left_cancel' z.val h')
  rw [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hi).1),
    Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hj).1)] at ee
  exact ee

/-- Closed arcs admit a sharp one-point error, also at a tied endpoint. -/
lemma grid_count {B c : ℕ} (hp : 0 < B) (co : B.Coprime c)
    {x N : ℝ} (hn : 0 < N) {I : Finset ℕ} (hi : I ⊆ range B)
    (hit : ∀ i ∈ I, ∃ m : ℤ, |x + (c:ℝ)*i/B - m| ≤ 1/N) :
    (I.card : ℝ) ≤ (2/N + 1/B)*B := by
  have hB : (0:ℝ) < B := by exact_mod_cast hp
  choose! m hm using hit
  let f (i : ℕ) : ℤ := B * m i - (c : ℤ)*i
  let l := (B:ℝ)*x - B/N
  let r := (B:ℝ)*x + B/N
  have map (i) (h : i ∈ I) : f i ∈ Icc ⌈l⌉ ⌊r⌋ := by
    have a := mul_le_mul_of_nonneg_left (hm i h) hB.le
    rw [← abs_of_pos hB, ← abs_mul, abs_of_pos hB] at a
    have e : (B:ℝ)*(x + (c:ℝ)*i/B - m i) = B*x - f i := by
      unfold f
      push_cast
      field_simp
      ring
    rw [e, abs_le, mul_one_div] at a
    rw [mem_Icc, Int.ceil_le, Int.le_floor]
    unfold l r
    constructor <;> linarith
  have inj : Set.InjOn f ↑I := by
    intro i hi' j hj' eq
    have h : c*i ≡ c*j [MOD B] := by
      rw [Nat.modEq_iff_dvd]
      refine ⟨m j - m i, ?_⟩
      unfold f at eq
      push_cast
      linear_combination eq
    have e := Nat.ModEq.cancel_left_of_coprime co h
    rw [Nat.ModEq, Nat.mod_eq_of_lt (mem_range.mp (hi hi')),
      Nat.mod_eq_of_lt (mem_range.mp (hi hj'))] at e
    exact e
  have size := card_le_card_of_injOn f (fun i h => map i h) inj
  rcases I.eq_empty_or_nonempty with he | ⟨i,hi'⟩
  · rw [he,card_empty,Nat.cast_zero]; positivity
  have hle := mem_Icc.mp (map i hi')
  have cnt : (I.card:ℤ) ≤ ⌊r⌋ + 1 - ⌈l⌉ := by
    rw [← Int.card_Icc_of_le _ _ (by omega)]
    exact_mod_cast size
  have cR : (I.card:ℝ) ≤ (⌊r⌋:ℝ) + 1 - ⌈l⌉ := by exact_mod_cast cnt
  calc
    _ ≤ r + 1 - l := by linarith [Int.floor_le r, Int.le_ceil l]
    _ = _ := by unfold r l; field_simp; ring

end
end Height.Work1
