module

public import LonelyRunner.DenseGraph
public import LonelyRunner.DenseGeometry

@[expose] public section

namespace LonelyRunner

private theorem ordered_edge_budgets {V : Finset ℕ} {u v : ℕ} (hn : 0 < V.card) (hu : 0 < u) (huv : u < v)
    {t B D : ℝ} (ht : 0 < t) (hw : t ≤ denseWeight V (u,v))
    (hslab : ∀ x y : ℝ, 0 ≤ y → y < x → t*(x^2-y^2) ≤ denseDeviation x-denseDeviation y →
      t*(x+y) ≤ B ∧ t*(x^2-y^2) ≤ D) :
    t*((u/u.gcd v:ℕ):ℝ) ≤ B*V.card ∧ t*((v/v.gcd u:ℕ):ℝ) ≤ B*V.card ∧
    t*((u/u.gcd v:ℕ):ℝ)*((v/v.gcd u:ℕ):ℝ) ≤ D*(V.card:ℝ)^2 := by
  let n : ℝ := V.card
  let a : ℝ := (u/u.gcd v:ℕ)
  let b : ℝ := (v/u.gcd v:ℕ)
  let x := (b+a)*(1/(2*n))
  let y := (b-a)*(1/(2*n))
  have hn' : 0 < n := by dsimp only [n]; exact_mod_cast hn
  have ha : 0 < a := by
    dsimp only [a]; exact_mod_cast Nat.div_pos (Nat.le_of_dvd hu (Nat.gcd_dvd_left u v)) (Nat.gcd_pos_of_pos_left v hu)
  have hab : a ≤ b := by dsimp only [a,b]; exact_mod_cast Nat.div_le_div_right (c := u.gcd v) huv.le
  have hy : 0 ≤ y := mul_nonneg (sub_nonneg.mpr hab) (by positivity)
  have hyx : y < x := mul_lt_mul_of_pos_right (by linarith : b-a < b+a) (by positivity)
  have hw' : t ≤ n^2*((denseDeviation x-denseDeviation y)/(a*b)) := by
    change t ≤ max 0 (n^2*((denseDeviation x-denseDeviation y)/(a*b))) at hw
    exact (le_max_iff.mp hw).resolve_left ht.not_ge
  have he : x^2-y^2=a*b/n^2 := by dsimp [x,y]; field_simp; ring
  have he' : x+y=b/n := by dsimp [x,y]; field_simp; ring
  rw [← mul_div_assoc,le_div_iff₀ (mul_pos ha (ha.trans_le hab))] at hw'
  have hg : t*(x^2-y^2) ≤ denseDeviation x-denseDeviation y := by
    rw [he,← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos hn')]
    exact hw'.trans_eq (mul_comm _ _)
  obtain ⟨hb,hd⟩ := hslab x y hy hyx hg
  rw [he',← mul_div_assoc,div_le_iff₀ hn'] at hb
  rw [he,← mul_div_assoc,div_le_iff₀ (sq_pos_of_pos hn')] at hd
  rw [Nat.gcd_comm v u]
  exact ⟨(mul_le_mul_of_nonneg_left hab ht.le).trans hb,hb,(mul_assoc _ _ _).le.trans hd⟩

/-- Convert the circle budgets into bounds for both reduced numerators and their product
on every directed threshold edge, including the reversed orientation. -/
theorem threshold_edge_budgets {V W : Finset ℕ} (hn : 0 < V.card) (hp : ∀ u ∈ W,0 < u)
    {t B D : ℝ} (ht : 0 < t) (hslab : ∀ x y : ℝ, 0 ≤ y → y < x →
      t*(x^2-y^2) ≤ denseDeviation x-denseDeviation y → t*(x+y) ≤ B ∧ t*(x^2-y^2) ≤ D)
    {u v : ℕ} (he : (u,v) ∈ thresholdEdges V W t) :
    t*((u/u.gcd v:ℕ):ℝ) ≤ B*V.card ∧ t*((v/v.gcd u:ℕ):ℝ) ≤ B*V.card ∧
    t*((u/u.gcd v:ℕ):ℝ)*((v/v.gcd u:ℕ):ℝ) ≤ D*(V.card:ℝ)^2 := by
  rcases Finset.mem_union.mp he with h|h
  · obtain ⟨hm,hw⟩ := Finset.mem_filter.mp h
    obtain ⟨hW,hlt⟩ := Finset.mem_filter.mp hm
    exact ordered_edge_budgets hn (hp _ (Finset.mem_product.mp hW).1) hlt ht hw hslab
  · obtain ⟨⟨a,b⟩,hm,hpair⟩ := Finset.mem_map.mp h
    change (b,a)=(u,v) at hpair
    obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp hpair
    obtain ⟨hm,hw⟩ := Finset.mem_filter.mp hm
    obtain ⟨hW,hlt⟩ := Finset.mem_filter.mp hm
    obtain ⟨ha,hb,hd⟩ := ordered_edge_budgets hn (hp _ (Finset.mem_product.mp hW).1) hlt ht hw hslab
    exact ⟨hb,ha,(by ring : t*((b/b.gcd a:ℕ):ℝ)*((a/a.gcd b:ℕ):ℝ)=t*((a/a.gcd b:ℕ):ℝ)*((b/b.gcd a:ℕ):ℝ)).le.trans hd⟩

end LonelyRunner
