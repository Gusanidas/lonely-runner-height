module

public import Height.Task2.Period

/-!
Independent prime-power translations in each coordinate. For a modulus q,
a step of 1/q has order q on the unit circle. Rotating a single digit by one
realises this step, including wraparound.
-/

@[expose] public section
noncomputable section
namespace Height.Work2
open MeasureTheory Finset Real
open scoped ComplexConjugate
local notation "𝕋" => UnitAddCircle

variable {d m M : ℕ}

def unitStep (q : ℕ) : 𝕋 := ↑(1 / (q : ℝ))
def step (i : Digit d M) : Torus d := Pi.single i.1 (unitStep (alph i))
def shift (w : Word (@alph d M)) : Torus d := ∑ i, (w i).val • step i

lemma kill_step (i : Digit d M) {k : ℕ} (hk : alph i ∣ k) : k • step i = 0 := by
  have he : k • unitStep (alph i) = 0 := by
    rw [← addOrderOf_dvd_iff_nsmul_eq_zero, unitStep, AddCircle.addOrderOf_period_div (alph_pos i)]
    exact hk
  funext j
  by_cases hj : j = i.1
  · subst j; simp [step, he]
  · simp [step, hj]

lemma rotate_smul {A : Type} [AddCommGroup A] {q : ℕ} (z : A) (hz : q • z = 0)
    (a : Fin q) : (finRotate q a).val • z = a.val • z + z := by
  cases q with
  | zero => exact Fin.elim0 a
  | succ q =>
    rw [coe_finRotate, ← succ_nsmul]
    split_ifs with h
    · subst a; simp [hz]
    · rfl

def rot (i : Digit d M) : Equiv.Perm (Word (@alph d M)) :=
  Equiv.piCongrRight (fun j => if j = i then finRotate (alph j) else Equiv.refl _)

lemma rot_apply (i : Digit d M) (w : Word (@alph d M)) (j : Digit d M) :
    rot i w j = if j = i then finRotate (alph j) (w j) else w j := by
  by_cases h : j = i <;> simp [rot, h]

lemma shift_rot (i : Digit d M) (w : Word (@alph d M)) :
    shift (rot i w) = shift w + step i := by
  unfold shift
  have h : step i = ∑ j : Digit d M, if j = i then step j else 0 := by simp
  rw [h, ← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  rw [rot_apply]
  by_cases h : j = i
  · subst j
    simp only [ite_true]
    exact rotate_smul _ (kill_step _ dvd_rfl) _
  · simp [h]

def support (d M q : ℕ) := (univ : Finset (Digit d M)).filter fun i => i.2.val ∣ q

lemma support_card {q x : ℕ} (hq : 0 < q) (hq' : q ≤ 2^x) (hd : d ≤ x) :
    (support d M q).card ≤ x * (x+1) := by
  have hin : Set.InjOn (fun i : Digit d M => (i.1, i.2.val)) ↑(support d M q) := by
    intro a _ b _ h
    change (a.1, a.2.val) = (b.1, b.2.val) at h
    exact Prod.ext (Prod.mk.inj h).1 (Subtype.ext (Prod.mk.inj h).2)
  rw [← card_image_of_injOn hin]
  refine (card_le_card (t := (univ : Finset (Fin d)) ×ˢ q.primeFactors) ?_).trans ?_
  · rintro _ hi
    obtain ⟨i, hi', rfl⟩ := mem_image.mp hi
    have hh : i.2.val ∣ q := (mem_filter.mp hi').2
    exact mem_product.mpr ⟨mem_univ _, Nat.mem_primeFactors.mpr
      ⟨(Nat.mem_primeFactors.mp i.2.property).1, hh, hq.ne'⟩⟩
  rw [card_product, card_univ, Fintype.card_fin]
  exact Nat.mul_le_mul hd (Nat.le_succ_of_le (count_primes hq hq'))

lemma inactive {r : Row d} (hd : r.q ∣ M) {i : Digit d M} (hi : i ∉ support d M r.q) :
    (M / r.q) • step i = 0 := by
  apply kill_step
  have hp := (Nat.mem_primeFactors.mp i.2.property).1
  have hn : ¬ i.2.val ∣ r.q := fun h => hi (mem_filter.mpr ⟨mem_univ _, h⟩)
  apply ((hp.coprime_iff_not_dvd.mpr hn).pow_left _).dvd_of_dvd_mul_right
  rw [Nat.div_mul_cancel hd]
  exact alph_dvd i

lemma local_phase {r : Row d} (hd : r.q ∣ M) (z : Torus d) :
    Reads (support d M r.q) (fun w => phase M r (z + shift w)) := by
  intro u v huv
  have he : (M / r.q) • shift u = (M / r.q) • shift v := by
    unfold shift
    rw [Finset.smul_sum, Finset.smul_sum]
    apply sum_congr rfl
    intro i _
    by_cases hi : i ∈ support d M r.q
    · rw [huv i hi]
    · rw [smul_comm, smul_comm (M / r.q) (v i).val, inactive hd hi, smul_zero, smul_zero]
  dsimp only
  rw [phase_add, phase_add]
  congr 1
  unfold phase
  rw [Finset.smul_sum, Finset.smul_sum]
  apply sum_congr rfl
  intro i _
  rw [smul_comm, smul_comm (M / r.q) (r.a i), show (M / r.q) • shift u i =
    (M / r.q) • shift v i from congrFun he i]

end Height.Work2
