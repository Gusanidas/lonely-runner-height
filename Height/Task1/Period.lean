module

public import Height.Task1.Shifts

@[expose] public section

namespace Height.Work1
open Finset
noncomputable section
open scoped Classical

def period (D v : ℕ) := D / D.gcd v
def slope (D v : ℕ) := v / D.gcd v

variable {D : ℕ} [NeZero D]

theorem period_dvd (D v : ℕ) : period D v ∣ D :=
  Nat.div_dvd_of_dvd (D.gcd_dvd_left v)

lemma period_pos (v : ℕ) : 0 < period D v :=
  Nat.pos_of_dvd_of_pos (period_dvd D v) (NeZero.pos _)

lemma unit_slope (v : ℕ) : (period D v).Coprime (slope D v) :=
  Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ (NeZero.pos D))

lemma period_mul (D v : ℕ) : period D v * v = D * slope D v := by
  have a : period D v * D.gcd v = D := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have b : D.gcd v * slope D v = v := Nat.mul_div_cancel' (Nat.gcd_dvd_right ..)
  calc
    _ = period D v * (D.gcd v * slope D v) := congrArg _ b.symm
    _ = _ := by rw [← mul_assoc, a]

lemma period_one (v : ℕ) : period D v = 1 ↔ D ∣ v := by
  constructor
  · intro h
    exact ⟨slope D v, by simpa [h] using period_mul D v⟩
  · intro h
    simp [period, Nat.gcd_eq_left h, Nat.div_self (NeZero.pos D)]

def Hit (N x : ℝ) : Prop := ∃ m : ℤ, |x - m| ≤ 1/N

lemma hit_add_int {N x : ℝ} (m : ℤ) : Hit N (x + m) ↔ Hit N x := by
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a - m, by rw [Int.cast_sub, ← sub_add, ← add_sub_right_comm]; exact ha⟩
  · rintro ⟨a,ha⟩
    exact ⟨a + m, by simpa using ha⟩

def phase (D v : ℕ) (t : ℝ) (z : ℕ) := (v:ℝ) * (t + z / (D:ℝ))

lemma phase_add (v : ℕ) (t : ℝ) (z y : ℕ) :
    phase D v t (z + y) = phase D v t z + (slope D v : ℝ) * y / period D v := by
  have h : (period D v:ℝ) * v = D * slope D v := by exact_mod_cast period_mul D v
  have := period_pos (D := D) v
  have := NeZero.pos D
  unfold phase
  push_cast
  field_simp
  linear_combination (y : ℝ) * h

lemma hit_mod {N t : ℝ} {z w v : ℕ} (e : z ≡ w [MOD period D v]) :
    Hit N (phase D v t z) ↔ Hit N (phase D v t w) := by
  obtain ⟨m,hm⟩ := Nat.modEq_iff_dvd.mp e
  have h : (w:ℝ) - z = period D v * (m:ℝ) := by exact_mod_cast hm
  have a : (period D v:ℝ) * v = D * slope D v := by exact_mod_cast period_mul D v
  have eq : phase D v t w = phase D v t z + (↑((slope D v:ℤ) * m):ℝ) := by
    have := NeZero.pos D
    unfold phase
    push_cast
    field_simp
    linear_combination (v:ℝ)*h + (m:ℝ)*a
  rw [eq, hit_add_int]

def hits (D : ℕ) [NeZero D] (v : ℕ) (N t : ℝ) : Finset (ZMod D) :=
  univ.filter fun z : ZMod D => Hit N (phase D v t z.val)

@[simp] lemma mem_hits {v : ℕ} {N t : ℝ} {z : ZMod D} :
    z ∈ hits D v N t ↔ Hit N (phase D v t z.val) := by simp [hits]

lemma reads_hits (v : ℕ) (N t : ℝ) : Reads (period D v) (hits D v N t) :=
  ⟨period_dvd D v, fun _ _ h => by rw [mem_hits, mem_hits, hit_mod h]⟩

lemma hit_shift {v z : ℕ} {N t : ℝ} {w : ZMod D} :
    w + (z : ZMod D) ∈ hits D v N t ↔ Hit N (phase D v t (w.val + z)) := by
  rw [mem_hits, hit_mod (shift_mod w z (period_dvd D v))]

variable {ι : Type*} {K : Finset ι} {E : ι → Finset (ZMod D)} {d : ι → ℕ}

/-- A subgrid of size B gives the same estimate after imposing arbitrary
conditions whose periods are coprime to B. -/
theorem fresh_hits_of_bound (reads : ∀ i ∈ K, Reads (d i) (E i)) {N : ℝ} (hn : 0 < N)
    (v : ℕ) (t : ℝ) {B : ℕ} (hb : B ∣ period D v) {b : ℝ}
    (hbound : ∀ n : ℕ, (n:ℝ) ≤ (2/N + 1/B)*B → (n:ℝ) ≤ b*B) :
    Fresh K E (fun i => (d i).primeFactors) B.primeFactors (hits D v N t) b := by
  have hd := period_pos (D := D) v
  have hp := Nat.pos_of_dvd_of_pos hb hd
  obtain ⟨u,hu⟩ := hb
  have co := (unit_slope (D := D) v).of_dvd_left (show B ∣ period D v from ⟨u,hu⟩)
  apply fresh_of_grid reads hp u
  intro A hA z
  apply hbound
  refine grid_count (x := phase D v t z.val) hp (co.mul_right hA) hn (filter_subset _ _) ?_
  intro i hi
  have h := hit_shift.mp (mem_filter.mp hi).2
  rw [phase_add] at h
  have eq : (slope D v:ℝ) * (↑(u*A*i) : ℝ) / period D v =
      (↑(slope D v * A) : ℝ) * i / B := by
    have hu' : (period D v:ℝ) = B * (u:ℝ) := by exact_mod_cast hu
    push_cast
    field_simp
    rw [hu']
    ring
  rw [eq] at h
  exact h

theorem fresh_hits (reads : ∀ i ∈ K, Reads (d i) (E i)) {N : ℝ} (hn : 0 < N)
    (v : ℕ) (t : ℝ) {B : ℕ} (hb : B ∣ period D v) :
    Fresh K E (fun i => (d i).primeFactors) B.primeFactors (hits D v N t) (2/N + 1/B) :=
  fresh_hits_of_bound reads hn v t hb fun _ h => h

theorem count_hits {N : ℝ} (hn : 0 < N) (v : ℕ) (t : ℝ) :
    ((hits D v N t).card:ℝ) ≤ (2/N + 1/(period D v:ℝ))*D := by
  have h := fresh_hits (D := D) (K := (∅ : Finset ℕ)) (E := fun _ => ∅)
    (d := id) (by simp) hn v t (dvd_refl _) ∅ (by simp) (by simp)
  simpa [avoid, ZMod.card] using h

end
end Height.Work1
