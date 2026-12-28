import Mathlib
import Defs.Local
import Nodes.«variant-40237b19».Context

open OeisA108864

theorem Opn.deficiencyMembership :
    ∀ N : ℕ, 0 < N → (∑ d ∈ N.properDivisors, d) ≤ N →
      ((∃ i, a i = N) ↔ N ≤ (∑ d ∈ N.properDivisors, d) + 10) := by
  sorry
