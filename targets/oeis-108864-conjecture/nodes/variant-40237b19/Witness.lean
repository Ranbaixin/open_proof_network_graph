import Mathlib

theorem witness :
    ∃ N : ℕ, 0 < N ∧ (∑ d ∈ N.properDivisors, d) ≤ N := by
  refine ⟨2, by decide, ?_⟩
  rw [Nat.properDivisors_eq_singleton_one_iff_prime.mpr Nat.prime_two, Finset.sum_singleton]
  decide
