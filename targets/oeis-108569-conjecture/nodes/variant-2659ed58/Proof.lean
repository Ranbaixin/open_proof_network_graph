import Mathlib
import Defs.Local
import Nodes.«variant-2659ed58».Context

open scoped Nat
open OeisA108569

theorem Opn.oddTermsUnbounded :
    ∀ b : ℕ, ∃ i, b < a i ∧ Odd (a i) := by
  -- The seed and its factorizations are recorded in FormalConjectures/OEIS/108569.lean
  -- (google-deepmind/formal-conjectures at 017f9f77ee75, theorem A_5095354107).
  -- Scaling both totient arguments by their common prime 3 gives unbounded odd terms.
  have h₁ : φ 5095354107 = 3393612288 := by
    rw [show 5095354107 = 1644193 * (1033 * 3) by norm_num,
      Nat.totient_mul (by decide), Nat.totient_mul (by decide),
      Nat.totient_prime (show Nat.Prime 1644193 by norm_num),
      Nat.totient_prime (show Nat.Prime 1033 by norm_num),
      Nat.totient_prime (show Nat.Prime 3 by decide)]
  have h₂ : φ 8488966395 = 3393612288 := by
    rw [show 8488966395 = 327317 * (19 * (13 * (7 * (5 * 3)))) by norm_num,
      Nat.totient_mul (by decide), Nat.totient_mul (by decide),
      Nat.totient_mul (by decide), Nat.totient_mul (by decide), Nat.totient_mul (by decide),
      Nat.totient_prime (show Nat.Prime 327317 by norm_num),
      Nat.totient_prime (show Nat.Prime 19 by decide),
      Nat.totient_prime (show Nat.Prime 13 by decide),
      Nat.totient_prime (show Nat.Prime 7 by decide),
      Nat.totient_prime (show Nat.Prime 5 by decide),
      Nat.totient_prime (show Nat.Prime 3 by decide)]
  have many (b : ℕ) : ∃ x, b < x ∧ Odd x ∧ A x ∧ 3 ∣ x ∧ 3 ∣ φ x := by
    induction b with
    | zero =>
      refine ⟨5095354107, by decide, by decide, ⟨by decide, ?_⟩, by decide, ?_⟩
      · rw [h₁, show 5095354107 + 3393612288 = 8488966395 by decide, h₂]
      · rw [h₁]; decide
    | succ b ih =>
      obtain ⟨x, hx, odd, ⟨pos, eq⟩, dx, dt⟩ := ih
      have h3 : Nat.Prime 3 := by decide
      refine ⟨3*x, by omega, (show Odd 3 by decide).mul odd, ⟨by omega, ?_⟩,
        dvd_mul_right _ _, ?_⟩
      · rw [Nat.totient_mul_of_prime_of_dvd h3 dx, ← mul_add,
          Nat.totient_mul_of_prime_of_dvd h3 (dvd_add dx dt), ← eq]
      · rw [Nat.totient_mul_of_prime_of_dvd h3 dx]
        exact dvd_mul_right _ _
  intro b
  obtain ⟨x, hx, odd, hA, _, _⟩ := many b
  exact ⟨Nat.count A x, by rw [a, Nat.nth_count hA]; exact ⟨hx, odd⟩⟩
