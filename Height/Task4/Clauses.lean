module

public import Height.Task4.Blocks
public import Height.Task4.Vendor.CslibFrontier.Logics.Propositional.CNF

/-! One clause per forbidden local bit pattern. A failing constant test
on the empty support contributes the empty clause. -/
public section
namespace Height.Work4
open Finset Cslib.Logic.PL

variable {n : ℕ}

private theorem one_test (S : Finset (Fin n)) (f : (Fin n → Bool) → Bool)
    (hf : ∀ b c, (∀ i ∈ S, b i = c i) → f b = f c) :
    ∃ C : Finset (Clause (Fin n)), C.card ≤ 2^S.card ∧
      ∀ b, (∀ c ∈ C, Clause.eval b c = true) ↔ f b = true := by
  classical
  let pat (b : Fin n → Bool) : S → Bool := fun i => b i
  let ban (p : S → Bool) : Clause (Fin n) :=
    S.attach.toList.map fun i => (i.val, !(p i))
  have hban (p : S → Bool) (b) : Clause.eval b (ban p) = true ↔ pat b ≠ p := by
    rw [Clause.eval_eq_true_iff]
    constructor
    · rintro ⟨l, hl, he⟩ h
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hl
      subst p
      simp [pat] at he
    · intro h
      obtain ⟨i, hi⟩ := Function.ne_iff.mp h
      refine ⟨(i.val, !(p i)), List.mem_map.mpr ⟨i, by simp, rfl⟩, ?_⟩
      change b i.val ≠ p i at hi
      change b i.val = !(p i)
      revert hi
      cases b i.val <;> cases p i <;> decide
  let bad := (univ.filter fun b => f b ≠ true).image pat
  refine ⟨bad.image ban, card_image_le.trans ((card_le_univ bad).trans (by simp)), fun b => ?_⟩
  constructor
  · intro h
    by_contra hb
    have hm : pat b ∈ bad := mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, hb⟩)
    exact (hban _ b).mp (h _ (mem_image_of_mem ban hm)) rfl
  · intro hb c hc
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hc
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hp
    apply (hban _ _).mpr
    intro heq
    exact (mem_filter.mp ha).2 ((hf b a (fun i hi => congrFun heq ⟨i,hi⟩)).symm.trans hb)

theorem compile_tests {ι : Type} [Fintype ι] [DecidableEq ι] {q : ι → ℕ}
    {x m : ℕ} (e : ι × Fin (4*x) ≃ Fin n) (hp : ∀ i, 0 < q i)
    (test : Fin m → Word q → Bool) (hm : m ≤ 2^x)
    (ht : ∀ j, ∃ J : Finset ι, J.card ≤ x * (x+1) ∧ Reads J (test j))
    (hsize : x + x * (x+1) * (4*x) ≤ x^4) :
    ∃ ψ : CNF (Fin n), ψ.length ≤ 2^(x^4) ∧
      ∀ b, CNF.eval b ψ = true ↔ ∀ j, test j (decode e hp b) = true := by
  classical
  choose J hJ hr using ht
  let S (j) := ((J j) ×ˢ (univ : Finset (Fin (4*x)))).image e
  have hs (j) : (S j).card ≤ x * (x+1) * (4*x) := by
    refine card_image_le.trans ?_
    rw [card_product, card_univ, Fintype.card_fin]
    exact Nat.mul_le_mul_right _ (hJ j)
  have localTest (j) : ∀ b c, (∀ l ∈ S j, b l = c l) →
      test j (decode e hp b) = test j (decode e hp c) := by
    intro b c h
    apply hr j
    intro i hi
    exact decode_eq e hp fun a => h _ (mem_image_of_mem e (mem_product.mpr ⟨hi, mem_univ a⟩))
  choose C hc he using fun j => one_test (S j) (fun b => test j (decode e hp b)) (localTest j)
  refine ⟨(univ.biUnion C).toList, ?_, fun b => ?_⟩
  · rw [length_toList]
    calc
      _ ≤ ∑ j, (C j).card := card_biUnion_le
      _ ≤ ∑ _j : Fin m, 2^(x * (x+1) * (4*x)) :=
        sum_le_sum fun j _ => (hc j).trans (Nat.pow_le_pow_right (by decide) (hs j))
      _ = m * 2^(x * (x+1) * (4*x)) := by simp
      _ ≤ 2^x * 2^(x * (x+1) * (4*x)) := Nat.mul_le_mul_right _ hm
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) hsize
  · rw [CNF.eval_eq_true_iff]
    constructor
    · intro h j
      exact (he j b).mp fun c hc' => h c (mem_toList.mpr (mem_biUnion.mpr ⟨j, mem_univ _, hc'⟩))
    · intro h c hc'
      obtain ⟨j, _, hj⟩ := mem_biUnion.mp (mem_toList.mp hc')
      exact (he j b).mpr (h j) c hj

end Height.Work4
