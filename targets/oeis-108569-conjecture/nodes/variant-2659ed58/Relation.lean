-- relation: refutes
import Mathlib
import Defs.Local

open OeisA108569

theorem relation :
    (∀ b : ℕ, ∃ i, b < a i ∧ Odd (a i)) → ¬ (∀ n, 0 < n → Even (a n)) := by
  intro unbounded even
  obtain ⟨i, lt, k, hk⟩ := unbounded (a 0)
  have pos : 0 < i := Nat.pos_of_ne_zero (fun e => lt.ne (congrArg a e.symm))
  obtain ⟨m, hm⟩ := even i pos
  omega
