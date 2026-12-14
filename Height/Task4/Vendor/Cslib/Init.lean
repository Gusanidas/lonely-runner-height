-- Adapted for Height.Task4 on Lean 4.36. See integration/Task4/frontier.py.
/-
Copyright (c) 2025 Jesse Alama. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jesse Alama
-/

module -- shake: keep-downstream, shake: keep-all

public import Mathlib.Init
public import Mathlib.Tactic.Common
public import Height.Task4.Vendor.Cslib.Tactic.GrindAttrs
public import Height.Task4.Vendor.Cslib.Tactic.Membership

/-!
# CSLib Initialization

This is the root file in CSLib: it is imported by virtually *all* CSLib files.
For this reason, the imports of this file are carefully curated.

Similar to Mathlib.Init, this file imports linters that should be active by default
throughout the CSLib library.
-/
