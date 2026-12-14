module

public import Height.Assembly.Comparison
public import Height.Task6.Retained

/-! Row construction and budget bounds for the comparison in §5. -/
@[expose] public section
noncomputable section
namespace Height.Work6

open MeasureTheory Finset
open scoped Classical
local notation "𝕋" => UnitAddCircle

theorem norm_eq_mem_ends {r : ℝ} {t : 𝕋} (ht : ‖t‖ = r) :
    t ∈ ({(r : 𝕋), ((-r : ℝ) : 𝕋)} : Finset 𝕋) := by
  induction t using QuotientAddGroup.induction_on with
  | _ y =>
    have hr := (norm_nonneg (a := (y : 𝕋))).trans_eq ht
    rw [UnitAddCircle.norm_eq, abs_eq hr] at ht
    have hzero : ((round y : ℝ) : 𝕋) = 0 :=
      (AddCircle.coe_eq_zero_iff 1).mpr ⟨round y, by simp⟩
    have he : ((y - (round y : ℝ) : ℝ) : 𝕋) = (y : 𝕋) := by
      rw [AddCircle.coe_sub, hzero, sub_zero]
    rcases ht with hp | hn
    · simp [← he, hp]
    · simp [← he, hn]

def arcRow {d : ℕ} (a : Vec d) (ha : a ≠ 0) (q : ℕ) (hq : 0 < q)
    (r : ℝ) (outside : Bool) : Row d where
  a := a
  nz := ha
  q := q
  pos := hq
  forbid := if outside then {t | r < ‖t‖} else {t | ‖t‖ ≤ r}
  measurable := by
    cases outside
    · exact (isClosed_le continuous_norm continuous_const).measurableSet
    · exact (isOpen_lt continuous_const continuous_norm).measurableSet
  ends := {(r : 𝕋), ((-r : ℝ) : 𝕋)}
  boundary := by
    cases outside
    · exact fun _ ht => norm_eq_mem_ends (frontier_le_subset_eq continuous_norm continuous_const ht)
    · exact fun _ ht => norm_eq_mem_ends (frontier_lt_subset_eq continuous_const continuous_norm ht).symm

theorem arcRow_ends {d : ℕ} {a : Vec d} (ha : a ≠ 0) {q : ℕ} (hq : 0 < q)
    (r : ℝ) (outside : Bool) : (arcRow a ha q hq r outside).ends.card ≤ 2 := by
  unfold arcRow
  exact (card_insert_le _ _).trans (by simp)

theorem append_free {d x : ℕ} {b : Vec d} {I : Speeds}
    (hfree : FreeTo b (2^(x^114))) (hI : ¬ Model.Exceptional b x I) (e : Fin I.card ≃ ↥I) :
    FreeTo (Fin.append b (fun j => ((e j).val : ℤ))) (2^(x^114)) := by
  intro a ha hz
  let c : Vec d := fun i => a (Fin.castAdd I.card i)
  let k : ↥I → ℤ := fun v => a (Fin.natAdd d (e.symm v))
  let h : ℕ → ℤ := fun v => if hv : v ∈ I then k ⟨v, hv⟩ else 0
  have hca : size c ≤ 2^(x^114) :=
    Work2.size_le.mpr fun i => Work2.size_le.mp ha _
  have hh (v : ℕ) (hv : v ∈ I) : h v = k ⟨v, hv⟩ := dite_eq_left hv
  have hka : ∀ v ∈ I, (h v).natAbs ≤ 2^(x^114) := fun v hv => by
    rw [hh _ hv]
    exact Work2.size_le.mp ha _
  have hsum : (∑ j : Fin I.card, a (Fin.natAdd d j) * ((e j).val : ℤ)) =
      ∑ v ∈ I, h v * (v:ℤ) := by
    rw [← sum_coe_sort I]
    apply Fintype.sum_equiv e
    intro j
    rw [hh _ (e j).property]
    simp [k]
  have hz' : dot c b + (∑ v ∈ I, h v * (v:ℤ)) = 0 := by
    simpa [dot, Fin.sum_univ_add, c, hsum] using hz
  have hzero : ∀ v ∈ I, h v = 0 := by
    by_contra! hn
    apply hI
    have hneg : size (-c) ≤ 2^(x^114) := by
      apply Work2.size_le.mpr
      simpa using Work2.size_le.mp hca
    refine ⟨h, -c, hn, hka, hneg, ?_⟩
    have hdot : dot (-c) b = -dot c b := by
      simp [dot, neg_mul, sum_neg_distrib]
    rw [hdot]
    omega
  have hsum0 : (∑ v ∈ I, h v * (v:ℤ)) = 0 :=
    sum_eq_zero fun v hv => by rw [hzero v hv, zero_mul]
  have hc0 : c = 0 := hfree c hca (by simpa [hsum0] using hz')
  funext i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective i
  cases j with
  | inl j =>
      exact congrFun hc0 j
  | inr j =>
      simpa [h, k, (e j).property] using hzero (e j).val (e j).property

/-- The bound works uniformly for every current exponent at least X. -/
theorem comparison_budget {n X J x d m : ℕ} {β : ℝ} (p : Model.Params n X J β)
    (hx : X ≤ x) (hd : 1 ≤ d) (hdx : d ≤ x) (R : Fin m → Row d)
    (hc : cost R ≤ 1 + 20*n*2^x) :
    (cutoff R ((n:ℝ)⁻¹^12)) * (2^x)^(x^110) ≤ 2^(x^114) := by
  have hn : 1 ≤ n := by have := p.large; omega
  have hx32 := p.scale.trans hx
  have hlen : (2*n)^32 ≤ 2^x := p.length.trans (Nat.pow_le_pow_right (by decide) hx)
  have hn25 : n^25 ≤ 2^x := by
    calc
      _ ≤ (2*n)^25 := Nat.pow_le_pow_left (by omega) _
      _ ≤ (2*n)^32 := Nat.pow_le_pow_right (by omega) (by decide)
      _ ≤ _ := hlen
  have hxpow (k : ℕ) : k ≤ 2^k := by
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ]; have := Nat.one_le_pow k 2 (by decide); omega
  have hconst : 21000 ≤ 2^x :=
    (by decide : 21000 ≤ 2^15).trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hb : cost R ≤ 21*n*2^x := by
    have h1 : 1 ≤ n * 2^x := Nat.mul_pos (by omega) (by positivity)
    calc
      _ ≤ 1 + 20*n*2^x := hc
      _ ≤ n*2^x + 20*n*2^x := Nat.add_le_add_right h1 _
      _ = _ := by ring
  have hcut : cutoff R ((n:ℝ)⁻¹^12) ≤ 2^(5*x) := by
    unfold cutoff
    apply Nat.ceil_le.mpr
    have hnpos : (0:ℝ) < n := by positivity
    have he : 1000 * (d:ℝ)^2 * (cost R : ℝ) / (((n:ℝ)⁻¹)^12)^2 =
        1000 * (d:ℝ)^2 * (cost R : ℝ) * (n:ℝ)^24 := by
      rw [← pow_mul, inv_pow, div_inv_eq_mul]
    rw [he]
    have hprod : 1000 * d^2 * cost R * n^24 ≤ 2^(5*x) := calc
      _ ≤ 1000 * x^2 * (21*n*2^x) * n^24 := by gcongr
      _ = 21000 * x^2 * n^25 * 2^x := by ring
      _ ≤ 2^x * (2^x)^2 * 2^x * 2^x := by have := hxpow x; gcongr
      _ = _ := by rw [← pow_mul, ← pow_add, ← pow_add, ← pow_add]; congr 1; omega
    exact_mod_cast hprod
  calc
    _ ≤ 2^(5*x) * (2^x)^(x^110) := Nat.mul_le_mul_right _ hcut
    _ = 2^(5*x + x^111) := by
      rw [← pow_mul, ← pow_add]
      congr 2
      rw [pow_succ' x 110]
    _ ≤ 2^(x^114) := by
      apply Nat.pow_le_pow_right (by decide)
      have hxp : x ≤ x^111 := by
        simpa using Nat.pow_le_pow_right (show 0 < x by omega) (show 1 ≤ 111 by decide)
      have hx3 : 6 ≤ x^3 :=
        (by decide : 6 ≤ 2^3).trans (Nat.pow_le_pow_left (by omega) 3)
      calc
        _ ≤ 6 * x^111 := by omega
        _ ≤ x^3 * x^111 := Nat.mul_le_mul_right _ hx3
        _ = _ := by rw [← pow_add]

theorem comparison_error {n X J k : ℕ} {β : ℝ} (p : Model.Params n X J β)
    (hk : k ≤ 3) :
    2 * ((n:ℝ)⁻¹^12) ≤ β * (2 / ((n+1 : ℕ) : ℝ))^k := by
  have hn : (2 : ℝ) ≤ n := by
    exact_mod_cast ((by decide : 2 ≤ 2^32).trans p.large)
  have hinv : (n:ℝ)⁻¹ ≤ 2 / ((n+1 : ℕ) : ℝ) := by
    push_cast
    simpa [one_div] using (div_le_div_iff₀ (by positivity : (0:ℝ) < n)
      (by positivity : (0:ℝ) < (n:ℝ)+1)).mpr (show (1:ℝ)*((n:ℝ)+1) ≤ 2*n by linarith)
  have hβ : (n:ℝ)⁻¹ ≤ β := (inv_le_iff_one_le_mul₀ (by positivity)).2 (by simpa [mul_comm] using p.betan)
  have hi : (n:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hn8 : (2 : ℝ) ≤ (n:ℝ)^8 :=
    (by norm_num : (2:ℝ) ≤ 2^8).trans (pow_le_pow_left₀ (by norm_num) hn _)
  have hdiv : 2 * ((n:ℝ)⁻¹^12) ≤ (n:ℝ)⁻¹^4 := by
    rw [show 12 = 8+4 by decide, pow_add, ← mul_assoc]
    conv_rhs => rw [← one_mul ((n:ℝ)⁻¹^4)]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    simpa using hn8
  calc
    _ ≤ (n:ℝ)⁻¹^4 := hdiv
    _ ≤ (n:ℝ)⁻¹^(1+k) := pow_le_pow_of_le_one (by positivity) hi (by omega)
    _ = (n:ℝ)⁻¹ * (n:ℝ)⁻¹^k := by rw [pow_add, pow_one]
    _ ≤ _ := mul_le_mul hβ (pow_le_pow_left₀ (by positivity) hinv _)
      (by positivity) p.beta.le

end Height.Work6
