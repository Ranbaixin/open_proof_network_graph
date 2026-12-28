-- relation: refutes
import Mathlib
import Defs.Local

open OeisA260194

theorem relation :
    (∀ m k : ℕ, 10*a m + 21*k ≤ 10*a (m+k) + 117 ∧
      10*a (m+k) ≤ 10*a m + 44*k + 3104) →
      ¬ (∀ d > 0, ∃ n, a (n + 1) = a n + d) := by
  intro bounds jumps
  obtain ⟨n, he⟩ := jumps 315 (by decide)
  have h := (bounds n 1).2
  omega
