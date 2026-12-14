-- Adapted for Height.Task4 on Lean 4.36. See integration/Task4/frontier.py.
/-
Copyright (c) 2026 Samuel Schlesinger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Samuel Schlesinger
-/

module
-- upstream: candidate

public import Height.Task4.Vendor.CslibFrontier.Init
public import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Find

public section

namespace List
variable {α : Type*}

/-- Backport of the duplicate-freeness lemma missing on Lean 4.36. -/
theorem nodup_eraseDups [BEq α] [LawfulBEq α] {l : List α} : l.eraseDups.Nodup := by
  induction l using (measure List.length).wf.induction
  rename_i l ih
  cases l with
  | nil => exact nodup_nil
  | cons a l =>
    rw [eraseDups_cons, nodup_cons]
    exact ⟨by simp, ih _ (Nat.lt_succ_of_le (length_filter_le _ _))⟩

/-- Filtering the indexed entries to their first positions computes `eraseDups`. -/
theorem eraseDups_eq_map_fst_filter_zipIdx [BEq α] [LawfulBEq α] (l : List α) :
    l.eraseDups = (l.zipIdx.filter fun p => l.idxOf p.1 == p.2).map Prod.fst := by
  induction l using List.reverseRecOn with
  | nil => rfl
  | append_singleton l a ih =>
    rw [eraseDups_append, ih, zipIdx_append, Nat.zero_add, filter_append, map_append]
    have hprefix : (l.zipIdx.filter fun p => (l ++ [a]).idxOf p.1 == p.2) =
        l.zipIdx.filter fun p => l.idxOf p.1 == p.2 :=
      filter_congr fun p hp => by rw [idxOf_append_of_mem (fst_mem_of_mem_zipIdx hp)]
    rw [hprefix, zipIdx_singleton]
    by_cases ha : a ∈ l
    · simp [removeAll, ha, idxOf_append_of_mem ha, (idxOf_lt_length_of_mem ha).ne]
    · simp [removeAll, eraseDups_cons, ha, idxOf_append_of_notMem ha]

variable [DecidableEq α]

@[simp] theorem toFinset_eraseDups (l : List α) : l.eraseDups.toFinset = l.toFinset := by
  ext
  simp

/-- The length of `eraseDups` is the number of distinct entries. -/
theorem length_eraseDups (l : List α) : l.eraseDups.length = l.toFinset.card := by
  rw [← toFinset_eraseDups, toFinset_card_of_nodup nodup_eraseDups]

end List
