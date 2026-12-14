module

public import Height.Task1.WindowBudget

@[expose] public section

namespace Height.Work1
open Real Finset MeasureTheory
noncomputable section
open scoped Classical

def faster (V : Speeds) (X : ℝ) := V.filter fun v : ℕ => X < (v:ℝ)

variable {V S : Speeds} {X σ : ℝ} {N : ℕ}

@[simp] lemma mem_faster {v : ℕ} : v ∈ faster V X ↔ v ∈ V ∧ X < (v:ℝ) := mem_filter

lemma faster_subset (h : (topSpeed S:ℝ) ≤ X) : faster V X ⊆ V \ S := by
  intro v hv
  obtain ⟨hV,gt⟩ := mem_faster.mp hv
  exact mem_sdiff.mpr ⟨hV, fun hs => gt.not_ge ((Nat.cast_le.mpr
    (show v ≤ topSpeed S from Finset.le_sup (f := id) hs)).trans h)⟩

lemma faster_mono {Y : ℝ} (xy : X ≤ Y) : faster V Y ⊆ faster V X := by
  intro v hv
  obtain ⟨mem,h⟩ := mem_faster.mp hv
  exact mem_faster.mpr ⟨mem,xy.trans_lt h⟩

private lemma log_cover {a b k t t' : ℝ} (cov : WeakCover N V) (hn : (0:ℝ) < N)
    (hk : 0 < k) (hx : 0 < X) (ha : 0 < a) (ab : a ≤ b)
    (eb : b = k/(4*(N:ℝ)^2*X)) (sg : t' = t ∨ t' = -t)
    (keep : ∀ v ∈ V \ faster V X, ∀ m : ℤ,
      1/(N:ℝ) + k/(2*N^2) ≤ |v*t-m|) :
    log b - log a ≤ ∑ v ∈ faster V X, volume.real (window a b N t' v) := by
  have bp := ha.trans_le ab
  rw [← Real.volume_real_Icc_of_le (log_le_log ha ab)]
  apply length_cover (faster V X) (window a b N t') _ (fun v _ => window_finite a b N t' v)
  intro y hy
  obtain ⟨v,hv,m,hm⟩ := cover_hit cov (t'+exp y)
  rw [mul_add] at hm
  have f : X < (v:ℝ) := by
    by_contra! le
    have h := keep v (mem_sdiff.mpr ⟨hv,fun h => le.not_gt (mem_faster.mp h).2⟩)
    obtain ⟨n,e⟩ := reflected sg v m
    have lo := h n
    rw [← e] at lo
    have small : (v:ℝ)*exp y ≤ k/(4*N^2) := by
      refine (mul_le_mul le ((le_log_iff_exp_le bp).mp hy.2) (exp_pos _).le hx.le).trans ?_
      rw [eb]
      field_simp
      exact le_rfl
    have nn : 0 ≤ (v:ℝ)*exp y := by positivity
    have lt : k/(4*(N:ℝ)^2) < k/(2*(N:ℝ)^2) := by field_simp; norm_num
    obtain ⟨l,u⟩ := abs_le.mp hm
    rcases le_abs.mp lo with c|c <;> linarith
  exact ⟨v,mem_faster.mpr ⟨hv,f⟩,hy,m,hm⟩

private lemma middle_total {N b R a t t' : ℝ} {W : Speeds}
    (hn : 8 ≤ N) (hp : Positive W) (hb : 0 < b) (hr : 1 ≤ R)
    (span : ∀ v ∈ W, v*b ≤ R) (sep : Separated W (error N t))
    (side : ∀ v ∈ W, ∀ u : ℝ, 0 < u → Hit N (v*t'+u) → error N t v / (2*N) ≤ u) :
    ∑ v ∈ W, volume.real (window a b N t' v) ≤
      8*(1+log N) + W.card*(2/N*log (R*(2*N))) := by
  have recip := separated_reciprocals (A := W) (x := error N t) (l := 1) (h := N)
    (by norm_num) (by linarith) (fun v hv => (sep.gt v hv).le)
    (fun v _ => error_upper (by linarith) _ _)
    (fun u hu v hv e => (sep.gap u hu v hv e).le)
  simp only [one_div,inv_one,log_one,sub_zero] at recip
  refine (sum_le_sum (fun v hv => middle_window (a := a) hn (hp v hv) hb hr (span v hv)
    (sep.gt v hv) (side v hv))).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  simp only [one_div]
  exact add_le_add (mul_le_mul_of_nonneg_left recip (by norm_num)) le_rfl

/-- Multiplication by the cutoff factor removes more than sqrt(k/2)
speeds. The log intervals are only used on the chosen side of the time. -/
theorem step_count (H : GrowthInput σ N V S) (hs : 0 < σ) (hs' : σ < 1)
    (hx : 0 < X) (start : (topSpeed S:ℝ) ≤ X) (count : 0 < (faster V X).card) :
    (faster V X).card <
      2 * (faster V X \ faster V (stepFactor σ N * X)).card^2 := by
  by_contra! thin
  let T := spanFactor σ N
  let R := stepFactor σ N
  let A := faster V X
  let F := faster V (R*X)
  let W := A \ F
  let k : ℝ := A.card
  let b := k/(4*(N:ℝ)^2*X)
  let a := b/T
  have hn := large_N hs hs' H.large
  have np : (0:ℝ) < N := by linarith
  have ht : 1 < T := span_gt hs hn
  have hr : 1 < R := step_gt hs hn
  have tp : 0 < T := by linarith
  have rp : 0 < R := by linarith
  have kp : 0 < k := Nat.cast_pos.mpr count
  have bp : 0 < b := by unfold b; positivity
  have ap : 0 < a := div_pos bp tp
  have ab : a ≤ b := div_le_self bp.le ht.le
  have sub : F ⊆ A := faster_mono (le_mul_of_one_le_left hx.le hr.le)
  have km : k ≤ (1-σ)*N/2 := (Nat.cast_le.mpr
    (card_le_card (faster_subset (V := V) start))).trans H.margin
  have kn : k ≤ N := by nlinarith [mul_pos hs np]
  have hW : Positive W := fun v hv =>
    H.valid.1 v (mem_faster.mp (mem_sdiff.mp hv).1).1
  have ss : S ⊆ V \ A := fun _ hv => mem_sdiff.mpr
    ⟨H.subset hv,fun ha => (mem_sdiff.mp (faster_subset start ha)).2 hv⟩
  have eq : V \ (V \ A) = A := by ext v; simp [A]
  have tc : 2*(squareList W).card ≤ A.card :=
    (Nat.mul_le_mul_left 2 (square_cost W)).trans thin
  obtain ⟨t,pass⟩ := slack H sdiff_subset ss (square_pos hW) (by rw [eq]; exact count)
    (by rw [eq]; exact tc)
  rw [eq] at pass
  have sep := square_separated (W := W) (t := t) np
    (fun v hv m => lt_of_lt_of_le (lt_add_of_pos_right _
      (show 0 < k/(2*N^2) by positivity)) (pass v (mem_union_right _ hv) m))
  obtain ⟨t',sg,side⟩ := choose_side (by linarith : (8:ℝ) ≤ N) sep
  have lower := log_cover H.cover np kp hx ap ab rfl sg
    (fun v hv => pass v (mem_union_left _ hv))
  have gap : log b - log a = log T := by unfold a; rw [log_div bp.ne' tp.ne']; ring
  rw [gap] at lower
  have span (v) (hv : v ∈ W) : v*b ≤ R := by
    obtain ⟨va,vf⟩ := mem_sdiff.mp hv
    have le : (v:ℝ) ≤ R*X :=
      not_lt.mp (fun e => vf (mem_faster.mpr ⟨(mem_faster.mp va).1,e⟩))
    apply (mul_le_mul_of_nonneg_right le bp.le).trans
    unfold b
    field_simp
    nlinarith
  have mid := middle_total (a := a) (by linarith : (8:ℝ) ≤ N) hW bp hr.le span sep side
  have per (v) (hv : v ∈ F) : volume.real (window a b N t' v) ≤
      2/N*log T + 16/((N:ℝ)^2*k) :=
    beyond_window hn hs kp hx rfl rfl (mem_faster.mp hv).2 t'
  have fast := sum_le_card_nsmul _ _ _ per
  rw [nsmul_eq_mul] at fast
  have le : (F.card:ℝ) ≤ k := Nat.cast_le.mpr (card_le_card sub)
  have lg := log_pos ht
  have fast' := fast.trans (mul_le_mul_of_nonneg_right le (by positivity))
  have sz : 2*(W.card:ℝ)^2 ≤ k := by unfold k; exact_mod_cast thin
  have lt := window_budget hs hs' H.large kp km (Nat.cast_nonneg _) sz
  have upper := (add_le_add mid fast').trans_lt lt
  rw [show W = A \ F from rfl, sum_sdiff sub] at upper
  exact lower.not_gt upper

end
end Height.Work1
