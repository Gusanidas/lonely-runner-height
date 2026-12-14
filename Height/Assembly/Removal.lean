module

public import Height.Assembly.Accounting

@[expose] public section

/-! Interface between the model and Section 6. The ordinary and elimination
steps must supply a real chain of updates. The final two numerical estimates
and the transition from measure to cardinality are discharged here. -/
set_option maxRecDepth 4096

namespace Height
open MeasureTheory Real Schedule

/-- The mathematical part still needed in §6, before the last bit count.
All the hypotheses on the rows come directly from Proposition 5.1. -/
def RemovalGoal (J K : ℕ) : Prop :=
  ∀ {n : ℕ} {V : Speeds}, K^4 ≤ n → Valid (n+1) V → WeakCover (n+1) V →
  ∀ (B : Speeds) (d M : ℕ) (b : Vec d) (v : Fin B.card ≃ ↥B) (R : Fin B.card → Row d),
    B.Nonempty → B ⊆ V → 1 ≤ d → d ≤ Model.dim (beta J) J → 1 ≤ M →
    (∀ i, ∃ u ∈ B, b i = (u:ℤ)) →
    (∀ i, (R i).q ∣ M ∧ (R i).q ≤ 2^(Model.cap (beta J) J (scale K n)) ∧
        size (R i).a ≤ 2^(Model.cap (beta J) J (scale K n)) ∧
        ((R i).q:ℤ) * ((v i).val:ℤ) = dot (R i).a b ∧ (R i).forbid = Model.block (n+1)) →
    volume.real (formalSet M R) ≤ 2 * Model.eta (beta J) →
    ∃ (S : Speeds) (k e h : ℕ), S ⊆ V ∧ avoidance (n+1) S ≤ 1/2^119 ∧
      height S ≤ (2:ℝ)^h ∧ Updates n (scale K n) (initial J (scale K n)) k e h ∧
      k ≤ operations J (scale K n) ∧ e ≤ dimension J

theorem majority_of_model {J K : ℕ} (a : Admissible J K) (uyar : UyarGoal)
    (model : Model.ModelGoal) (remove : RemovalGoal J K) : MajorityGoal (onset J K) := by
  intro N V hn valid cover
  have start := (growth J K).trans hn
  cases N with
  | zero => have := Descent.min_two start; omega
  | succ n =>
    have hn' := count hn
    have p := params a hn'
    have four : 4 ≤ n+1 := by have := p.large; omega
    obtain ⟨B,d,M,b,v,R,ne,sub,d1,dmax,mp,gens,rows,small⟩ := model p valid cover
    obtain ⟨S,k,e,h,subS,avoid,bound,u,hk,he⟩ :=
      remove hn' valid cover B d M b v R ne sub d1 dmax mp gens rows small
    have pos : Positive S := fun v hv => valid.1 v (subS hv)
    have big := uyar S pos (n+1) four avoid
    have sne := (Descent.majority_size big).1
    have top := Work1.top_positive pos sne
    have gcd := Work1.divisor_pos pos sne
    have hp : 0 < height S := by unfold height; positivity
    refine ⟨S,subS,big,?_⟩
    apply (log_le_log hp bound).trans
    rw [log_pow]
    have l : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    exact (mul_le_of_le_one_right (by positivity) l).trans
      ((Nat.cast_le.mpr (updates_bound a (by omega) u hk he)).trans (bits_sqrt a hn))

end Height
