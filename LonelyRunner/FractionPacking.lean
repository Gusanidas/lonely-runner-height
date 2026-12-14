module

public import LonelyRunner.DivisorStripping

@[expose] public section

namespace LonelyRunner

open Finset

private theorem strip_function (L M : ℕ) (hL : 0 < L) (hLM : L^2 ≤ M) :
    ∃ f : ℕ → ℕ, ∀ n, 0 < n → 0 < f n ∧ f n ∣ n ∧ f n ≤ M ∧
      (f n ≤ L → ∀ p ∈ (n/f n).primeFactors,M < p) := by
  classical
  have H (n : ℕ) : ∃ d : ℕ, 0 < n → 0 < d ∧ d ∣ n ∧ d ≤ M ∧ (d ≤ L → ∀ p ∈ (n/d).primeFactors,M < p) := by
    by_cases hn : 0 < n
    · rcases exists_strip_divisor _ _ hL hLM n hn with ⟨d,hd,hld,hdM⟩ | ⟨d,hd,hd0,hdL,hr⟩
      · exact ⟨d,fun _ => ⟨hL.trans hld,hd,hdM,fun h => (hld.not_ge h).elim⟩⟩
      · exact ⟨d,fun _ => ⟨hd0,hd,hdL.trans ((by nlinarith : L ≤ L^2).trans hLM),fun _ => hr⟩⟩
    · exact ⟨1,fun h => (hn h).elim⟩
  exact ⟨fun n => (H n).choose,fun n => (H n).choose_spec⟩

private theorem stripped_card (A B : Finset ℕ) (T : Finset (ℕ × ℕ)) (M : ℕ) (d e : ℕ × ℕ → ℕ)
    (hsep : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → M < quotientHeight x y)
    (hd : ∀ x ∈ T, d x ∣ x.1 ∧ e x ∣ x.2)
    (hpos : ∀ x ∈ T, 0 < x.1 ∧ 0 < x.2)
    (hbudget : ∀ x ∈ T, ∀ y ∈ T, d x*e y ≤ M)
    (hmap : ∀ x ∈ T, x.1/d x ∈ A ∧ x.2/e x ∈ B) :
    T.card ≤ A.card*B.card := by
  let f (x : ℕ × ℕ) := (x.1/d x,x.2/e x)
  have heq (x : ℕ × ℕ) (hx : x ∈ T) : x=((f x).1*d x,(f x).2*e x) :=
    Prod.ext (Nat.div_mul_cancel (hd x hx).1).symm (Nat.div_mul_cancel (hd x hx).2).symm
  have hinj : Set.InjOn f (T:Set (ℕ × ℕ)) := by
    intro x hx y hy hxy
    by_contra hn
    have H := hsep x hx y hy hn
    have H₁ : 0 < (f x).1 := Nat.div_pos (Nat.le_of_dvd (hpos x hx).1 (hd x hx).1) (Nat.pos_of_dvd_of_pos (hd x hx).1 (hpos x hx).1)
    have H₂ : 0 < (f x).2 := Nat.div_pos (Nat.le_of_dvd (hpos x hx).2 (hd x hx).2) (Nat.pos_of_dvd_of_pos (hd x hx).2 (hpos x hx).2)
    have he := quotientHeight_stripped (d := d x) (e := e x) (f := d y) (g := e y) H₁ H₂
    have hrep : y=((f x).1*d y,(f x).2*e y) := hxy ▸ heq y hy
    rw [← heq x hx,← hrep] at he
    exact H.not_ge (he.trans (max_le (hbudget x hx y hy) (hbudget y hy x hx)))
  have H := Finset.card_le_card_of_injOn f (fun x hx => Finset.mem_product.mpr (hmap x hx)) hinj
  simpa only [Finset.card_product] using H

/-- Count a separated family of fractions in an anchored rectangle by dividing its coordinates.
The last term counts the pairs of rough residual coordinates. -/
theorem separated_rectangle_card (T : Finset (ℕ × ℕ)) (L M X Y : ℕ) (hL : 0 < L) (hLM : L^2 ≤ M)
    (hT : ∀ x ∈ T, x.1 ∈ Ioc 0 X ∧ x.2 ∈ Ioc 0 Y)
    (hs : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → M < quotientHeight x y) :
    T.card ≤ (X/L)*Y+X*(Y/L)+(roughUpTo M X).card*(roughUpTo M Y).card := by
  classical
  obtain ⟨f,hf⟩ := strip_function L M hL hLM
  let U := T.filter (fun x => L < f x.1)
  let V := T.filter (fun x => L < f x.2)
  let W := T.filter (fun x => f x.1 ≤ L ∧ f x.2 ≤ L)
  have HP (x : ℕ × ℕ) (hx : x ∈ T) := And.intro (Finset.mem_Ioc.mp (hT x hx).1).1 (Finset.mem_Ioc.mp (hT x hx).2).1
  have hcover : T ⊆ U ∪ V ∪ W := by
    intro x hx; by_cases h : L < f x.1
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hx,h⟩))
    by_cases j : L < f x.2
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hx,j⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,by omega,by omega⟩)
  have hb (n Z : ℕ) (hn : n ∈ Ioc 0 Z) (h : L < f n) : n/f n ∈ Ioc 0 (Z/L) := by
    have hp := (Finset.mem_Ioc.mp hn).1
    have F := hf n hp
    exact mem_Ioc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hp F.2.1) F.1,(Nat.div_le_div_left h.le hL).trans (Nat.div_le_div_right (Finset.mem_Ioc.mp hn).2)⟩
  have hr (n Z : ℕ) (hn : n ∈ Ioc 0 Z) (h : f n ≤ L) : n/f n ∈ roughUpTo M Z := by
    have hp := (Finset.mem_Ioc.mp hn).1
    have F := hf n hp
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hp F.2.1) F.1,(Nat.div_le_self _ _).trans (Finset.mem_Ioc.mp hn).2⟩,F.2.2.2 h⟩
  have hu : U.card ≤ (X/L)*Y := by
    have H := stripped_card (Ioc 0 (X/L)) (Ioc 0 Y) U M (fun x => f x.1) (fun _ => 1)
      (fun x hx y hy => hs x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
      (fun x hx => ⟨(hf _ (HP x (mem_filter.mp hx).1).1).2.1,one_dvd _⟩)
      (fun x hx => HP x (mem_filter.mp hx).1)
      (fun x hx _ _ => by simpa using (hf _ (HP x (mem_filter.mp hx).1).1).2.2.1)
      (fun x hx => ⟨hb _ _ (hT x (mem_filter.mp hx).1).1 (mem_filter.mp hx).2,by simpa using (hT x (mem_filter.mp hx).1).2⟩)
    simpa using H
  have hv : V.card ≤ X*(Y/L) := by
    have H := stripped_card (Ioc 0 X) (Ioc 0 (Y/L)) V M (fun _ => 1) (fun x => f x.2)
      (fun x hx y hy => hs x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
      (fun x hx => ⟨one_dvd _,(hf _ (HP x (mem_filter.mp hx).1).2).2.1⟩)
      (fun x hx => HP x (mem_filter.mp hx).1)
      (fun _ _ y hy => by simpa using (hf _ (HP y (mem_filter.mp hy).1).2).2.2.1)
      (fun x hx => ⟨by simpa using (hT x (mem_filter.mp hx).1).1,hb _ _ (hT x (mem_filter.mp hx).1).2 (mem_filter.mp hx).2⟩)
    simpa using H
  have hw := stripped_card (roughUpTo M X) (roughUpTo M Y) W M (fun x => f x.1) (fun x => f x.2)
    (fun x hx y hy => hs x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
    (fun x hx => ⟨(hf _ (HP x (mem_filter.mp hx).1).1).2.1,(hf _ (HP x (mem_filter.mp hx).1).2).2.1⟩)
    (fun x hx => HP x (mem_filter.mp hx).1)
    (fun _ hx _ hy => (Nat.mul_le_mul (mem_filter.mp hx).2.1 (mem_filter.mp hy).2.2).trans (by simpa [sq] using hLM))
    (fun x hx => ⟨hr _ _ (hT x (mem_filter.mp hx).1).1 (mem_filter.mp hx).2.1,hr _ _ (hT x (mem_filter.mp hx).1).2 (mem_filter.mp hx).2.2⟩)
  have hu1 := Finset.card_le_card hcover
  have hu2 := Finset.card_union_le (U ∪ V) W
  have hu3 := Finset.card_union_le U V
  omega

end LonelyRunner
