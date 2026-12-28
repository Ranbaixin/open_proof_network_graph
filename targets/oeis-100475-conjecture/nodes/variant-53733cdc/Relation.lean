-- relation: refutes
import Mathlib
import Defs.Local

open Nat List
open OeisA100475

theorem relation :
    (∀ n : ℕ, (∀ x : ℕ, 1 < x → ∀ k : ℕ, 10^(k+4) ≤ aStartAt x (n+k)) ↔ 9 ≤ n) →
    ¬ (∃ x : ℕ, 0 < x ∧ x ≠ 1 ∧ IsUltimatelyPeriodic (aStartAt x)) := by
  rintro growth ⟨x,pos,diff,N,P,hP,period⟩
  have periodic (j : ℕ) : aStartAt x (N + j*P) = aStartAt x N := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, period _ (by omega), ih]
  let t := aStartAt x N
  let k := N + (t+9)*P - 9
  have m : t+9 ≤ (t+9)*P := Nat.le_mul_of_pos_right _ hP
  have big : t ≤ k := by unfold k; omega
  have step : 9+k = N + (t+9)*P := by unfold k; omega
  have lo := (growth 9).mpr (by decide) x (by omega) k
  rw [step, periodic] at lo
  have high : t < 10^(k+4) :=
    lt_of_lt_of_le (lt_of_le_of_lt (show t ≤ k+4 by omega) (Nat.lt_two_pow_self : k+4 < 2^(k+4)))
      (Nat.pow_le_pow_left (by decide : 2 ≤ 10) (k+4))
  exact high.not_ge lo
