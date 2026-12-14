module

public import Height.Round3
public import Height.Task12.Stage

@[expose] public section

namespace Height.Work12

open Finset Removal Schedule
open scoped Classical

noncomputable section

variable {n X start D U : ℕ} {a : ℝ} {V : Speeds}

/-- At a mask-free restart, the two counters record successful halvings and
eliminations. Interrupted stages charge their ordinary steps to the latter. -/
private structure Restart (n X start D U : ℕ) (V : Speeds) where
  run : Ledger n X start D V
  halvings : ℕ
  clear : run.state.aux.m = 0
  small : fraction n run.deficit ≤ 1/(U:ℝ)
  mass : run.deficit * 2^halvings ≤ n
  count : halvings ≤ X+1
  work : run.steps ≤ 3*halvings + 4*run.eliminated

private def Restart.rank (s : Restart n X start D U V) : ℕ :=
  s.halvings + s.run.eliminated

private lemma Restart.rank_le (s : Restart n X start D U V) : s.rank ≤ X+D+1 := by
  have he : s.run.eliminated ≤ D := (Nat.le_add_left _ _).trans s.run.dimension
  have hr := s.count
  unfold rank
  omega

private lemma Restart.budget (s : Restart n X start D U V)
    (t : Ledger n X start D V) (ht : t.steps ≤ s.run.steps+3)
    (he : t.eliminated = s.run.eliminated) : t.steps ≤ 6*(X+D+1) := by
  have hd : t.eliminated ≤ D := (Nat.le_add_left _ _).trans t.dimension
  have hr := s.count
  have hw := s.work
  omega

private lemma Restart.interrupt (s : Restart n X start D U V)
    (t : Ledger n X start D V) (hd : t.deficit ≤ s.run.deficit)
    (hw : t.steps ≤ s.run.steps+4) (he : t.eliminated = s.run.eliminated+1)
    (hc : t.state.aux.m = 0) :
    ∃ s' : Restart n X start D U V, s.rank < s'.rank := by
  have hwork := s.work
  refine ⟨⟨t, s.halvings, hc, (fraction_mono hd).trans s.small,
    (Nat.mul_le_mul_right _ hd).trans s.mass, s.count, by omega⟩, ?_⟩
  dsimp [rank]
  omega

private lemma Restart.halve (s : Restart n X start D U V) (p : Limits n X D U a)
    (hnz : 1 ≤ s.run.deficit) (t : Ledger n X start D V) (hd : 2*t.deficit ≤ s.run.deficit)
    (hw : t.steps ≤ s.run.steps+3) (he : t.eliminated = s.run.eliminated)
    (hc : t.state.aux.m = 0) :
    ∃ s' : Restart n X start D U V, s.rank < s'.rank := by
  have hlog := (p.room 0 (Nat.zero_le _)).length
  have hnX : n ≤ 2^X := by
    calc
      _ ≤ 2*n := by omega
      _ ≤ 2^(Nat.clog 2 (2*n)) := Nat.le_pow_clog (by decide) _
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)
  have hr : s.halvings ≤ X := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    exact ((Nat.le_mul_of_pos_left _ (by omega : 0 < s.run.deficit)).trans s.mass).trans hnX
  have hmass : t.deficit * 2^(s.halvings+1) ≤ n := by
    calc
      _ = (2*t.deficit) * 2^s.halvings := by rw [pow_succ]; ring
      _ ≤ _ := (Nat.mul_le_mul_right _ hd).trans s.mass
  have hwork := s.work
  have hdef : t.deficit ≤ s.run.deficit := by omega
  refine ⟨⟨t,s.halvings+1,hc,(fraction_mono hdef).trans s.small,
    hmass,by omega,by omega⟩, ?_⟩
  dsimp [rank]
  omega

private def Finished (n X start D : ℕ) (V : Speeds) : Prop :=
  ∃ t : Ledger n X start D V, t.found ∧ t.steps ≤ 6*(X+D+1)

private lemma finish_run (p : Limits n X D U a) (extract : ExtractionGoal) (close : CloseGoal)
    (update : UpdateGoal) (hV : Valid (n+1) V) (hw : WeakCover (n+1) V)
    (s₀ : Restart n X start D U V) : Finished n X start D V := by
  let possible : Finset ℕ := (range (X+D+2)).filter fun r =>
    ∃ s : Restart n X start D U V, r = s.rank
  have reached (s : Restart n X start D U V) : s.rank ∈ possible := by
    have h := s.rank_le
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), ⟨s,rfl⟩⟩
  obtain ⟨r, hr, hmax⟩ := possible.exists_max_image id ⟨s₀.rank, reached s₀⟩
  obtain ⟨s, hs⟩ := (mem_filter.mp hr).2
  have maximal : ¬ ∃ t : Restart n X start D U V, s.rank < t.rank := by
    rintro ⟨t, ht⟩
    have h := hmax _ (reached t)
    exact ht.not_ge (hs ▸ h)
  by_cases hk : s.run.deficit = 0
  · by_cases hf : s.run.clean
    · exact ⟨s.run, zero_found p extract close hV hw s.run.state s.run.dim_le
        s.run.cost hf s.clear hk, s.budget _ (Nat.le_add_right _ _) rfl⟩
    · obtain ⟨t, hsteps, he, hd, hc⟩ := s.run.eliminate hV p.n1 hf
      exact (maximal (s.interrupt t hd.le (by omega) he hc)).elim
  · have hk' : 1 ≤ s.run.deficit := Nat.succ_le_of_lt (Nat.pos_of_ne_zero hk)
    rcases run_stage p extract close update hV hw s.run hk' s.clear s.small with
      ⟨t, ht, hsteps, he⟩ | ⟨t, hd, hsteps, he, hc⟩ | ⟨t, hd, hsteps, he, hc⟩
    · exact ⟨t, ht, s.budget t hsteps he⟩
    · exact (maximal (s.halve p hk' t hd hsteps he hc)).elim
    · exact (maximal (s.interrupt t hd hsteps he hc)).elim

private lemma from_initial (p : Limits n X D U a) (extract : ExtractionGoal) (close : CloseGoal)
    (update : UpdateGoal) (hV : Valid (n+1) V) (hw : WeakCover (n+1) V)
    (s : State n V) (hd : s.d ≤ D) (hc : s.aux.m = 0) (hcost : s.cost ≤ 2^start)
    (hformal : s.formal ≤ (1/(U:ℝ))^2/8) : Finished n X start D V := by
  let ledger : Ledger n X start D V := ⟨s,0,0,start,.init le_rfl,hcost,hd⟩
  rcases initial_or_small p extract hV s hcost hc hformal with h | h
  · exact ⟨ledger,h,Nat.zero_le _⟩
  · have hn : s.deficit ≤ n := by have := deficit_card s hV; omega
    let first : Restart n X start D U V :=
      ⟨ledger,0,hc,h.le,by simpa [ledger] using hn,Nat.zero_le _,Nat.zero_le _⟩
    exact finish_run p extract close update hV hw first

theorem result : Height.Task12 := by
  intro t9 t10 t11 n V hn hV hw B d M b v R hB hsub hd hd' hM hgen hrows hsmall
  have p := production_limits hn
  obtain ⟨s, hdim, hclear, hcost, hformal⟩ :=
    t9.2 p.upos rfl standard hn hV B d M b v R hB hsub hd hd' hM hgen hrows hsmall
  obtain ⟨t, hfound, hsteps⟩ :=
    from_initial p t10.1 t11.1 (t11.2 t9.1 t10.2) hV hw s hdim hclear hcost hformal
  obtain ⟨S, hS, hav, hheight⟩ := hfound
  exact ⟨S,t.steps,t.eliminated,t.bits,hS,hav,hheight,t.trace,hsteps,
    (Nat.le_add_left _ _).trans t.dimension⟩

end
end Height.Work12
