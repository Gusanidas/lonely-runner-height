module

public import Height.Task1.Square
public import Height.Task1.Load

@[expose] public section

namespace Height.Work1
open Finset Real
noncomputable section
open scoped Classical

variable {p r a j : ℕ} {V W : Speeds}

def frequencies (p r : ℕ) (W : Speeds) : Speeds :=
  (Icc 1 r ×ˢ W).image fun iv => p^iv.1 * iv.2

lemma frequencies_card (p r : ℕ) (W : Speeds) :
    (frequencies p r W).card ≤ r * W.card := by
  unfold frequencies
  exact card_image_le.trans (by simp)

lemma frequencies_pos (hp : p.Prime) (hw : Positive W) : Positive (frequencies p r W) := by
  intro u hu
  obtain ⟨⟨i,v⟩,h,rfl⟩ := mem_image.mp hu
  exact Nat.mul_pos (pow_pos hp.pos _) (hw _ (mem_product.mp h).2)

def charge (x : ℕ → ℝ) (p r j v : ℕ) :=
  ∑ i ∈ Icc 1 r, if v.factorization p + i = j ∧ x (p^i*v) ≤ (↑(p^i : ℕ):ℝ)
    then 1/(↑(p^i : ℕ):ℝ) else 0

lemma charge_nonneg (x : ℕ → ℝ) (p r j v : ℕ) : 0 ≤ charge x p r j v :=
  sum_nonneg fun _ _ => by split <;> positivity

/-- Each fixed i costs at most one unit over the *whole* block: each
speed has at most one relevant level, and at most p^i speeds lie in the
first p^i error cells. Thus no extra logarithm for multiplicities is needed. -/
theorem block_upper {x : ℕ → ℝ} (hp : p.Prime)
    (sep : Separated (frequencies p r W) x) (J : Finset ℕ) :
    ∑ j ∈ J, ∑ v ∈ W, charge x p r j v ≤ (r:ℝ) := by
  have one (i) (hi : i ∈ Icc 1 r) :
      (∑ v ∈ W, if x (p^i*v) ≤ (↑(p^i:ℕ):ℝ) then 1/(↑(p^i:ℕ):ℝ) else 0) ≤ 1 := by
    let A := W.filter fun v => x (p^i*v) ≤ (↑(p^i:ℕ):ℝ)
    let f (v : ℕ) := p^i*v
    have pos := pow_pos hp.pos i
    have sub : A.image f ⊆ frequencies p r W := by
      intro u hu
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
      exact mem_image.mpr ⟨(i,v),mem_product.mpr ⟨hi,(mem_filter.mp hv).1⟩,rfl⟩
    have sz : (A.image f).card ≤ p^i := by
      apply sep.count sub
      intro u hu
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
      exact (mem_filter.mp hv).2
    rw [card_image_of_injective A (show Function.Injective f from
      fun _ _ e => Nat.eq_of_mul_eq_mul_left pos e)] at sz
    rw [← sum_filter (fun v => x (p^i*v) ≤ (↑(p^i:ℕ):ℝ)) (fun _ => 1/(↑(p^i:ℕ):ℝ)),
      sum_const,nsmul_eq_mul,mul_one_div, div_le_iff₀ (by positivity : (0:ℝ) < (p^i:ℕ)),one_mul]
    exact_mod_cast sz
  have per (v i : ℕ) :
      (∑ j ∈ J, if v.factorization p + i = j ∧ x (p^i*v) ≤ (↑(p^i:ℕ):ℝ) then
        1/(↑(p^i:ℕ):ℝ) else 0) ≤
        if x (p^i*v) ≤ (↑(p^i:ℕ):ℝ) then 1/(↑(p^i:ℕ):ℝ) else 0 := by
    by_cases e : x (p^i*v) ≤ (↑(p^i:ℕ):ℝ)
    · simp only [e, and_true, ite_true, sum_ite_eq]
      split <;> first | positivity | exact le_rfl
    · simp only [e, and_false, ite_false, sum_const_zero, le_refl]
  rw [sum_comm]
  calc
    _ ≤ ∑ v ∈ W, ∑ i ∈ Icc 1 r, if x (p^i*v) ≤ (↑(p^i:ℕ):ℝ) then
        1/(↑(p^i:ℕ):ℝ) else 0 := by
      apply sum_le_sum
      intro v _
      unfold charge
      rw [sum_comm]
      exact sum_le_sum fun i _ => per v i
    _ ≤ _ := by
      rw [sum_comm]
      simpa using sum_le_card_nsmul _ _ _ one

lemma moving_mono {D d : ℕ} (dv : d ∣ D) : moving V d ⊆ moving V D := by
  intro v hv
  obtain ⟨h,nd⟩ := mem_moving.mp hv
  exact mem_moving.mpr ⟨h,fun h' => nd (dv.trans h')⟩

lemma level_period {v : ℕ} (hp : p.Prime) (hv : 0 < v) (hm : ¬p^j ∣ v) :
    ∃ i : ℕ, 1 ≤ i ∧ period (p^j) v = p^i ∧ v.factorization p + i = j := by
  have pos := pow_pos hp.pos j
  have h : v.factorization p < j := not_le.mp (mt (hp.pow_dvd_iff_le_factorization hv.ne').mpr hm)
  have test (i : ℕ) : period (p^j) v ∣ p^i ↔ j ≤ v.factorization p + i := by
    rw [period_dvd_iff pos, hp.pow_dvd_iff_le_factorization (by have := hp.pos; positivity),
      Nat.factorization_mul hv.ne' (pow_pos hp.pos _).ne', Finsupp.add_apply,
      Nat.factorization_pow_self hp]
  obtain ⟨i,_,e⟩ := (Nat.dvd_prime_pow hp).mp (period_dvd (p^j) v)
  have lo := (test i).mp (dvd_of_eq e)
  have hi := (test (j-v.factorization p)).mpr (by omega)
  rw [e, Nat.pow_dvd_pow_iff_le_right hp.one_lt] at hi
  exact ⟨i,by omega,e,by omega⟩

lemma hit_error {D : ℕ} [NeZero D] {v : ℕ} {N t : ℝ} (hn : 0 < N)
    {z : ZMod D} (hit : z ∈ hits D v N t) :
    error N t (period D v*v) ≤ period D v := by
  obtain ⟨b,hb⟩ := mem_hits.mp hit
  have pd := period_pos (D := D) v
  have hd := NeZero.pos D
  let a : ℤ := (period D v:ℤ)*b - (slope D v:ℤ)*z.val
  have e : ((period D v*v:ℕ):ℝ)*t - a = period D v * (phase D v t z.val - b) := by
    have rel : (period D v:ℝ)*v = D*slope D v := by exact_mod_cast period_mul D v
    unfold a phase
    push_cast
    field_simp
    linear_combination -(z.val:ℝ)*rel
  unfold error
  refine (mul_le_mul_of_nonneg_left (round_le _ a) hn.le).trans ?_
  rw [e,abs_mul,abs_of_pos (by positivity : (0:ℝ) < period D v)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb
    (Nat.cast_nonneg _)) hn.le).trans (by field_simp; exact le_rfl)

end
end Height.Work1
