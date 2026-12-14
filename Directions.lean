module

public import Pivots
public import Mathlib.Data.Finset.Sort
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-! Intervals for the three-speed lemma. Ordering real directions gives a
single block of partners shared by all candidate pivots. -/

namespace LonelyRunner.FirstFailure.ThreeSpeed
open Finset
variable {ι : Type*} [DecidableEq ι]

/-- A quarter of the sorted directions can see a second quarter at
comparable distances. Only the first four complete blocks are used. -/
theorem direction_blocks (s : Finset ι) (z : ι → ℝ)
    (hs : 6 ≤ s.card) (inj : Set.InjOn z s) :
    ∃ I ⊆ s, ∃ J ⊆ s, s.card ≤ 12*I.card ∧ s.card ≤ 24*J.card ∧
      ∀ i ∈ I, ∀ j ∈ J, ∀ k ∈ J, 0 < |z i-z k| ∧ |z i-z j| ≤ 2*|z i-z k| := by
  let g := (s.image z).orderEmbOfFin (card_image_iff.mpr inj)
  have mem (i : Fin s.card) : ∃ j ∈ s, z j = g i :=
    mem_image.mp (orderEmbOfFin_mem _ _ _)
  choose f hf eq using mem
  have mono : StrictMono (fun i => z (f i)) := by
    intro i j hij
    simpa only [eq] using (show g i < g j from g.strictMono hij)
  let b := s.card / 4
  have hb : 0 < b := by unfold b; omega
  have block (a : ℕ) (ha : a+b ≤ s.card) :
      ∃ T ⊆ s, T.card = b ∧ ∀ i ∈ T, ∃ j : Fin s.card, a ≤ j.val ∧ j.val < a+b ∧ f j = i := by
    let shift (i : Fin b) : Fin s.card := ⟨a+i.val, by omega⟩
    refine ⟨univ.image (fun i => f (shift i)), ?_, ?_, ?_⟩
    · intro i hi
      obtain ⟨j, _, rfl⟩ := mem_image.mp hi
      exact hf _
    · have inject : Function.Injective (fun i => f (shift i)) := by
        intro i j he
        have hh : shift i = shift j := mono.injective (congrArg z he)
        exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val hh))
      rw [card_image_of_injective _ inject, card_univ, Fintype.card_fin]
    · intro i hi
      obtain ⟨j, _, rfl⟩ := mem_image.mp hi
      exact ⟨shift j, Nat.le_add_right .., Nat.add_lt_add_left j.isLt _, rfl⟩
  have four : 4*b ≤ s.card := by unfold b; omega
  let l : Fin s.card := ⟨b, by omega⟩
  let m : Fin s.card := ⟨2*b, by omega⟩
  let r : Fin s.card := ⟨3*b, by omega⟩
  have mass : s.card ≤ 12*b := by unfold b; omega
  by_cases gap : 2*z (f m) ≤ z (f l) + z (f r)
  · obtain ⟨I, hi, hi', hi''⟩ := block (3*b) (by omega)
    obtain ⟨J, hj, hj', hj''⟩ := block b (by omega)
    refine ⟨I, hi, J, hj, by omega, by omega, ?_⟩
    intro i hip j hjp k hkp
    obtain ⟨x, hx, _, rfl⟩ := hi'' i hip
    obtain ⟨y, hy, hy', rfl⟩ := hj'' j hjp
    obtain ⟨w, _, hw, rfl⟩ := hj'' k hkp
    have h₁ : z (f r) ≤ z (f x) := mono.monotone (show r ≤ x from hx)
    have h₂ : z (f l) ≤ z (f y) := mono.monotone (show l ≤ y from hy)
    have h₃ : z (f w) < z (f m) := mono (show w < m from by change w.val < 2*b; omega)
    have h₄ : z (f m) < z (f r) := mono (show m < r from by change 2*b < 3*b; omega)
    have h₅ : z (f y) < z (f x) := mono (show y < x from by omega)
    simp only [abs_of_pos (show 0 < z (f x)-z (f w) by linarith),
      abs_of_pos (sub_pos.mpr h₅)]
    constructor <;> linarith
  · obtain ⟨I, hi, hi', hi''⟩ := block 0 (by omega)
    obtain ⟨J, hj, hj', hj''⟩ := block (2*b) (by omega)
    refine ⟨I, hi, J, hj, by omega, by omega, ?_⟩
    intro i hip j hjp k hkp
    obtain ⟨x, _, hx, rfl⟩ := hi'' i hip
    obtain ⟨y, hy, hy', rfl⟩ := hj'' j hjp
    obtain ⟨w, hw, _, rfl⟩ := hj'' k hkp
    have h₁ : z (f x) < z (f l) := mono (show x < l from by change x.val < b; omega)
    have h₂ : z (f y) < z (f r) := mono (show y < r from by change y.val < 3*b; omega)
    have h₃ : z (f m) ≤ z (f w) := mono.monotone (show m ≤ w from hw)
    have h₄ : z (f l) < z (f m) := mono (show l < m from by change b < 2*b; omega)
    have h₅ : z (f x) < z (f y) := mono (show x < y from by omega)
    rw [abs_of_neg (show z (f x) - z (f w) < 0 by linarith), abs_of_neg (sub_neg.mpr h₅)]
    constructor <;> linarith

noncomputable def err (u m : ι → ℤ) (N t : ℝ) (i : ι) : ℝ :=
  N * ((u i : ℝ) * t - m i)

/-- Apply the tie count after converting real distances to integer
determinants. The strict ratio q permits using geometric multipliers. -/
theorem projected_blocks (s : Finset ι) (u m : ι → ℤ) {N t : ℝ} {q : ℕ}
    (hs : 6 ≤ s.card) (hN : 0 < N)
    (sep : ∀ i ∈ s, ∀ j ∈ s, u i * m j = m i * u j → i = j)
    (pos : ∀ i ∈ s, 0 < u i) (distinct : Set.InjOn u s)
    (nonzero : ∀ i ∈ s, err u m N t i ≠ 0)
    (spread : ∀ j ∈ s, ∀ k ∈ s, 2*|err u m N t j| < q*|err u m N t k|) :
    ∃ I ⊆ s, ∃ J ⊆ s, s.card ≤ 16*I.card ∧
      ∀ i ∈ I, s.card < 60000*(J.image (proj u m i)).card ∧
      ∀ j ∈ J, ∀ k ∈ J, 0 < proj u m i k ∧ proj u m i j < q * proj u m i k := by
  let e := err u m N t
  let z (i : ι) := (u i : ℝ) / e i
  have det (i j : ι) : (u i : ℝ)*e j - (u j : ℝ)*e i =
      -N * ((u i * m j - m i * u j : ℤ) : ℝ) := by
    unfold e err
    push_cast
    ring
  have inj : Set.InjOn z s := by
    intro i hi j hj he
    have h := (div_eq_div_iff (nonzero i hi) (nonzero j hj)).mp he
    have hz := (det i j).symm.trans (sub_eq_zero.mpr h)
    have hc := (mul_eq_zero.mp hz).resolve_left (neg_ne_zero.mpr hN.ne')
    apply sep i hi j hj
    exact sub_eq_zero.mp (by exact_mod_cast hc)
  have formula (i) (hi : i ∈ s) (j) (hj : j ∈ s) :
      N * (proj u m i j : ℝ) = |e i| * (|e j| * |z i-z j|) := by
    have a : e i ≠ 0 := nonzero _ hi
    have b : e j ≠ 0 := nonzero _ hj
    have iden : e i * (e j * (z i-z j)) = -N * ((u i * m j - m i * u j : ℤ) : ℝ) := by
      rw [← det]
      unfold z
      field_simp
    unfold proj
    rw [← abs_mul, ← abs_mul, iden, abs_mul, abs_neg, abs_of_pos hN, Int.cast_abs]
  obtain ⟨I, hi, J, hj, many, large, ratio⟩ := direction_blocks s z hs inj
  obtain ⟨I', sub, enough, values⟩ := retain_pivots s I u m (fun _ => J)
    (by omega) hi many (fun _ _ => ⟨hj, large⟩) sep pos distinct
  refine ⟨I', sub.trans hi, J, hj, enough, ?_⟩
  intro i h
  refine ⟨values i h, ?_⟩
  intro j h₁ k h₂
  obtain ⟨hd, hb⟩ := ratio i (sub h) j h₁ k h₂
  have a : 0 < |e i| := abs_pos.mpr (nonzero i (hi (sub h)))
  have b : 0 < |e k| := abs_pos.mpr (nonzero k (hj h₂))
  have hp : 0 < N * (proj u m i k : ℝ) := by
    rw [formula i (hi (sub h)) k (hj h₂)]
    exact mul_pos a (mul_pos b hd)
  have hlt : N * (proj u m i j : ℝ) < (q:ℝ) * (N * (proj u m i k : ℝ)) := by
    rw [formula i (hi (sub h)) j (hj h₁), formula i (hi (sub h)) k (hj h₂),
      mul_left_comm (q:ℝ)]
    apply mul_lt_mul_of_pos_left _ a
    calc
      _ ≤ |e j| * (2 * |z i-z k|) := mul_le_mul_of_nonneg_left hb (abs_nonneg _)
      _ = 2 * |e j| * |z i-z k| := by ring
      _ < (q:ℝ) * |e k| * |z i-z k| :=
        mul_lt_mul_of_pos_right (spread j (hj h₁) k (hj h₂)) hd
      _ = _ := by ring
  rw [mul_left_comm (q:ℝ)] at hlt
  constructor
  · exact_mod_cast pos_of_mul_pos_right hp hN.le
  · exact_mod_cast lt_of_mul_lt_mul_left hlt hN.le

#print axioms projected_blocks
end LonelyRunner.FirstFailure.ThreeSpeed
