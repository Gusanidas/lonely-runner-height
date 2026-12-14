module

public import Height.Round3
public import Height.Task12.Bounds

@[expose] public section

namespace Height.Work12

open Removal Schedule

noncomputable section

/-- A state with its actual bit-budget trace. Each elimination also spends
one dimension, independent of when a stage is restarted. -/
structure Ledger (n X start D : ℕ) (V : Speeds) where
  state : State n V
  steps : ℕ
  eliminated : ℕ
  bits : ℕ
  trace : Updates n X start steps eliminated bits
  cost : state.cost ≤ 2^bits
  dimension : state.d + eliminated ≤ D

variable {n X start D U : ℕ} {a : ℝ} {V : Speeds}

abbrev Ledger.deficit (s : Ledger n X start D V) : ℕ := s.state.deficit
abbrev Ledger.clean (s : Ledger n X start D V) : Prop := s.state.clean X s.bits
abbrev Ledger.found (s : Ledger n X start D V) : Prop := Found n V s.bits

def Ledger.clear (s : Ledger n X start D V) : Ledger n X start D V :=
  {s with state := s.state.clear, cost := (clear_cost s.state).trans s.cost}

lemma Ledger.dim_le (s : Ledger n X start D V) : s.state.d ≤ D :=
  (Nat.le_add_right _ _).trans s.dimension

lemma Ledger.eliminate (s : Ledger n X start D V) (hV : Valid (n+1) V)
    (hn : 1 ≤ n) (hf : ¬ s.clean) :
    ∃ t : Ledger n X start D V, t.steps = s.steps+1 ∧ t.eliminated = s.eliminated+1 ∧
      t.deficit = s.deficit ∧ t.state.aux.m = 0 := by
  obtain ⟨t, hB, hd, hm, hcost⟩ := eliminate_state s.state hV hn s.cost hf
  let h' := 2*s.bits+X^128+Nat.clog 2 (6*n)
  have hdim : t.d + (s.eliminated+1) ≤ D := by have := s.dimension; omega
  let r : Ledger n X start D V :=
    ⟨t,s.steps+1,s.eliminated+1,h',s.trace.eliminate le_rfl,hcost,hdim⟩
  exact ⟨r,rfl,rfl,congrArg (missing V) hB,hm⟩

/-- Every exit carries all steps already performed in the current stage. -/
inductive StageResult (s : Ledger n X start D V) : Prop where
  | found (t : Ledger n X start D V) (ht : t.found)
      (steps : t.steps ≤ s.steps+3) (eliminated : t.eliminated = s.eliminated)
  | halved (t : Ledger n X start D V) (miss : 2*t.deficit ≤ s.deficit)
      (steps : t.steps ≤ s.steps+3) (eliminated : t.eliminated = s.eliminated)
      (clear : t.state.aux.m = 0)
  | interrupted (t : Ledger n X start D V) (miss : t.deficit ≤ s.deficit)
      (steps : t.steps ≤ s.steps+4) (eliminated : t.eliminated = s.eliminated+1)
      (clear : t.state.aux.m = 0)

private def estimate (a u : ℝ) : ℕ → ℝ
  | 0 => 1
  | j+1 => 2*a*u*estimate a u j + u^2/10000

private lemma estimate_three (ha : 1 ≤ a) {u : ℝ} (hu : 0 < u)
    (hsmall : a^4*u ≤ 1/1000000) : estimate a u 3 < u^2/1000 :=
  Halving.three (b₀ := estimate a u 0) (b₁ := estimate a u 1) (b₂ := estimate a u 2)
    ha hu hsmall le_rfl le_rfl le_rfl le_rfl

private lemma run_steps (p : Limits n X D U a) (extract : ExtractionGoal) (close : CloseGoal)
    (update : UpdateGoal) (hV : Valid (n+1) V) (hw : WeakCover (n+1) V)
    (s : Ledger n X start D V) (hk : 1 ≤ s.deficit) (hkn : s.deficit ≤ n)
    (hu : fraction n s.deficit ≤ 1/(U:ℝ))
    (fuel j : ℕ) (hj : j+fuel = 3)
    (t : Ledger n X start D V) (hcount : t.steps = s.steps+j)
    (helim : t.eliminated = s.eliminated) (hmiss : t.deficit ≤ s.deficit)
    (hwidth : t.state.aux.width ≤ (j:ℝ)*(2*fraction n s.deficit/1000))
    (hactual : t.clean → t.state.actual ≤ estimate a (fraction n s.deficit) j) :
    StageResult s := by
  by_cases hhalf : 2*t.deficit ≤ s.deficit
  · exact .halved t.clear hhalf (by change t.steps ≤ _; omega) helim rfl
  by_cases hf : t.clean
  · match fuel with
    | 0 =>
      have hj' : j = 3 := by omega
      subst j
      have hpu : 0 < fraction n s.deficit := by unfold fraction; positivity
      have hsmall : a^4*fraction n s.deficit ≤ 1/1000000 :=
        (mul_le_mul_of_nonneg_left hu (by positivity)).trans p.small
      have hlow := (hactual hf).trans_lt (estimate_three p.one hpu hsmall)
      have hw' : t.state.aux.width ≤ 6*fraction n s.deficit/1000 := by
        push_cast at hwidth
        linarith only [hwidth]
      exact .found t (three_found p extract close hV t.state t.dim_le t.cost hf hk hu
        (lt_of_not_ge hhalf) hw' hlow) (by omega) helim
    | fuel+1 =>
      obtain ⟨next, hdim, hsub, hcost, hw', hact⟩ := update (k := s.deficit) t.state
        (p.room _ t.dim_le) hV hw p.one p.exponential p.count p.scaleA hk hkn hmiss t.cost hf
      let r : Ledger n X start D V :=
        ⟨next,t.steps+1,t.eliminated,t.bits+X^6,t.trace.ordinary le_rfl,hcost,
          hdim ▸ t.dimension⟩
      have hwidth' : r.state.aux.width ≤ ((j+1:ℕ):ℝ)*(2*fraction n s.deficit/1000) := by
        change next.aux.width ≤ _
        push_cast
        linarith only [hw', hwidth]
      have hactual' (hr : r.clean) :
          r.state.actual ≤ estimate a (fraction n s.deficit) (j+1) :=
        (hact hr).trans (by
          change 2*a*fraction n s.deficit*t.state.actual + _ ≤ 2*a*fraction n s.deficit*
            estimate a (fraction n s.deficit) j + _
          have hcoeff : 0 ≤ 2*a*fraction n s.deficit := by
            unfold fraction
            have := p.one
            positivity
          exact add_le_add (mul_le_mul_of_nonneg_left (hactual hf) hcoeff) le_rfl)
      exact run_steps p extract close update hV hw s hk hkn hu fuel (j+1) (by omega) r
        (by change t.steps+1 = _; omega) helim ((deficit_mono hsub).trans hmiss) hwidth' hactual'
  · obtain ⟨r, hr, he, hm, hc⟩ := t.eliminate hV p.n1 hf
    exact .interrupted r (hm.trans_le hmiss) (by omega) (he.trans (congrArg (·+1) helim)) hc
termination_by fuel

lemma run_stage (p : Limits n X D U a) (extract : ExtractionGoal) (close : CloseGoal)
    (update : UpdateGoal) (hV : Valid (n+1) V) (hw : WeakCover (n+1) V)
    (s : Ledger n X start D V) (hk : 1 ≤ s.deficit) (hm : s.state.aux.m = 0)
    (hu : fraction n s.deficit ≤ 1/(U:ℝ)) : StageResult s := by
  have hkn : s.deficit ≤ n := (Nat.le_add_right _ _).trans_eq (deficit_card s.state hV)
  apply run_steps p extract close update hV hw s hk hkn hu 3 0 rfl s rfl rfl le_rfl
  · simp [empty_width _ hm]
  · intro _
    exact actual_le_one s.state

end
end Height.Work12
