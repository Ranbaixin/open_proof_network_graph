import Mathlib
import Defs.Local
import Nodes.«variant-53733cdc».Context

open Nat List
open OeisA100475

theorem Opn.decimalDelay :
    ∀ n : ℕ, (∀ x : ℕ, 1 < x → ∀ k : ℕ, 10^(k+4) ≤ aStartAt x (n+k)) ↔ 9 ≤ n := by
  sorry
