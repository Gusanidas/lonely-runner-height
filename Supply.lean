module

public import PairTests
public import Collisions

@[expose] public section

/-! Count actual witnesses, then sample uniformly over the row, including
frequencies that may vanish away from the chosen collisions. -/
namespace LonelyRunner.FirstFailure.ThreeSpeed
open Finset
variable {l r A J p q : ℕ} {N t : ℝ} {v : Fin l → ℕ}

/-- One slot per distinct rational center m_j / v_{f(j)}.
Cross multiplication avoids choosing representatives of a quotient. -/
def Centers (v : Fin l → ℕ) (N t : ℝ) (p : ℕ) (f : Fin r → Fin l) (m : Fin r → ℤ) : Prop :=
  Function.Injective f ∧
  (∀ i j, (v (f i):ℤ) * m j = m i * v (f j) → i = j) ∧
  ∀ i, |N * (v (f i) * t - m i)| ≤ (p:ℝ)

def Bad (v : Fin l → ℕ) (N : ℝ) (c : Record l r A p) : Prop :=
  ∃ t m, Pass (initials v) N t ∧ encodes c v N t m ∧ Centers v N t p (fun i => (c i).1) m

open scoped Classical in
noncomputable def hits (v : Fin l → ℕ) (N : ℝ) (q J : ℕ) (c : Record l r A p) :
    Finset (Label l A J) :=
  univ.filter fun z => witness c v N (frequency q v z)

/-- A useful pivot always supplies at least 40Ap vectors. -/
private lemma vector_budget {h b : ℕ} (half : r ≤ 2*h) (many : h < 60000*b)
    (enough : 4800000*p ≤ J*r) : 40*(A*p) ≤ b*(A*J) := by
  have t := Nat.mul_le_mul_left J (show r ≤ 120000*b by omega)
  have h' : 40*p ≤ b*J := by nlinarith only [enough,t]
  nlinarith only [Nat.mul_le_mul_left A h']

theorem witness_supply (hv : ∀ i, 0 < v i) (inj : Function.Injective v)
    (hN : 1 ≤ N) (hp : 0 < p) (hr : 12 ≤ r) (hq : 1 < q)
    (gap : 4*p < q*r) (enough : 4800000*p ≤ J*r) (hA : q^(J-1) ≤ A)
    (c : Record l r A p) (bad : Bad v N c) :
    r*(A*p) ≤ 120000*(hits v N q J c).card := by
  classical
  obtain ⟨t,m,pass,enc,hf,sep,near⟩ := bad
  let f (i : Fin r) := (c i).1
  let u (i : Fin r) : ℤ := v (f i)
  let e := err u m N t
  have pos (i) : 0 < u i := by unfold u; exact_mod_cast hv _
  have uniq : Function.Injective u := fun _ _ eq => hf (inj (Int.ofNat_inj.mp eq))
  have bound (j) : |e j| ≤ (p:ℝ) := by simpa only [e, err, u, f, Int.cast_natCast] using near j
  have hn : 0 < N := by linarith
  obtain ⟨one,apart⟩ := separated hn pass f hf m
  obtain ⟨s,half,large⟩ := large_half e one apart
  have spread (j : Fin r) (_ : j ∈ s) (k) (hk : k ∈ s) : 2*|e j| < q*|e k| := by
    have g : 4*(p:ℝ) < q*(r:ℝ) := by exact_mod_cast gap
    linarith only [g, bound j, mul_le_mul_of_nonneg_left (large k hk) (Nat.cast_nonneg q)]
  have nz (i : Fin r) (_ : i ∈ s) : e i ≠ 0 :=
    abs_pos.mp (lt_trans zero_lt_one (one i))
  obtain ⟨I, _, T, _, plenty, work⟩ := projected_blocks s u m (by omega) hn
    (fun i _ j _ => sep i j) (fun i _ => pos i) uniq.injOn nz spread
  have rows (i) (hi : i ∈ I) :
      ∃ R : Finset (Entry r A J), 40*(A*p) ≤ R.card ∧
      ∀ x ∈ R, ∀ y ∈ R, x ≠ y →
        ¬ (vec q u i x = vec q u i y ∧ vec q m i x = vec q m i y) := by
    obtain ⟨num,ratio⟩ := work i hi
    obtain ⟨R,count,ok⟩ := pivot_entries u m i T (pos i).ne' hq hA (by omega) ratio
    exact ⟨R, by rw [count]; exact vector_budget half num enough, ok⟩
  choose! R size distinct using rows
  have supply := labelled_supply I R (cell q e) (label f) (label_inj hf)
    (hits v N q J c) size (fun i _ => bin_bound e i _ hq hA hp bound)
    (fun i hi x hx y hy ne eq => mem_filter.mpr ⟨mem_univ _,
      from_collision c v hq hA hN enc i x y (distinct i hi x hx y hy ne) eq⟩)
  have ir : r ≤ 32*I.card := by omega
  nlinarith only [supply, Nat.mul_le_mul_right (A*p) ir, Nat.zero_le (I.card*(A*p))]

/-- The finite version with explicit integer parameters. The last
hypothesis is the number of samples, before the initial square budget. -/
theorem tests_of_parameters {B D : ℕ} {δ : ℝ}
    (hv : ∀ i, 0 < v i) (inj : Function.Injective v) (hN : 1 ≤ N)
    (hl : 0 < l) (hp : 0 < p) (hr : 12 ≤ r) (rp : r ≤ p)
    (hq : 1 < q) (gap : 4*p < q*r) (enough : 4800000*p ≤ J*r) (hA : q^(J-1) ≤ A)
    (hd : 0 < δ) (dr : δ*p ≤ (r:ℝ)) (size : l*(64*A*p+1) ≤ (2*l)^D)
    (samples : ((D:ℝ)+1) * p * Real.log (2*l) /
      (δ * p^2 / (120000 * A * J^2 * (l:ℝ)^3)) ≤ (B:ℝ)) :
    ∃ S : Finset ℕ, S.card ≤ B + l^2 ∧ (∀ x ∈ S, Supported v A x) ∧
      ∀ t, Pass S N t → ∀ (f : Fin r → Fin l) (m : Fin r → ℤ), ¬ Centers v N t p f m := by
  classical
  have hJ : 0 < J := Nat.pos_of_ne_zero (fun h => by rw [h, zero_mul] at enough; omega)
  have ha : 0 < A := lt_of_lt_of_le (by positivity) hA
  let : NeZero l := ⟨hl.ne'⟩
  let : NeZero J := ⟨hJ.ne'⟩
  let : NeZero A := ⟨ha.ne'⟩
  let records := univ.filter (Bad (r := r) (p := p) (A := A) v N)
  let α := δ * p^2 / (120000 * A * J^2 * (l:ℝ)^3)
  have supply : ∀ c ∈ records, α * Fintype.card (Label l A J) ≤ ((hits v N q J c).card:ℝ) := by
    intro c hc
    have count := witness_supply hv inj hN hp hr hq gap enough hA c (mem_filter.mp hc).2
    have cr : (r:ℝ)*(A*(p:ℝ)) ≤ 120000*((hits v N q J c).card:ℝ) := by exact_mod_cast count
    have dr' := mul_le_mul_of_nonneg_right dr (show (0:ℝ) ≤ A*(p:ℝ) by positivity)
    calc
      _ = δ*p * (A*(p:ℝ)) / 120000 := by
        simp only [α, Label, Entry, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul]
        field_simp
      _ ≤ _ := by linarith only [cr, dr']
  obtain ⟨S,cost,forms,covered⟩ := uniform_tests records v (frequency q v)
    (hits v N q J) (by linarith : 0 < N) hl hp rp (by unfold α; positivity : 0 < α)
    size samples supply (fun _ _ _ hz => (mem_filter.mp hz).2)
  refine ⟨S ∪ initials v, (card_union_le ..).trans (Nat.add_le_add cost (initial_cost _)), ?_, ?_⟩
  · intro x hx
    exact (mem_union.mp hx).elim (forms x) (initial_form hv inj ha)
  · intro t pass f m bad
    obtain ⟨c,idx,enc⟩ := encode f m bad.2.2 A
    have hc : c ∈ records := by
      refine mem_filter.mpr ⟨mem_univ _, t, m, (fun x hx => pass x (mem_union_right _ hx)), enc, ?_⟩
      rwa [show (fun i => (c i).1) = f from funext idx]
    obtain ⟨x,hx,b,hb⟩ := covered c hc t m enc
    exact (pass x (mem_union_left _ hx) b).not_ge hb.le

#print axioms witness_supply
#print axioms tests_of_parameters
end LonelyRunner.FirstFailure.ThreeSpeed
