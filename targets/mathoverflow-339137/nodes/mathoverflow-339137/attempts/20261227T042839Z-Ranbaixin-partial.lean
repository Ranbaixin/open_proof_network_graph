/-
Copyright 2025 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Mathlib
import Defs.Local
import Defs.ProblemGreensOpenProblems28

/-! Mathoverflow 339137 — imported from google-deepmind/formal-conjectures (FormalConjectures/Mathoverflow/339137.lean at d8d031d4998c78575159ccab9a7a9e95ce043883, Apache-2.0); stated as the registry states it; the names it takes from its file or the registry's library are ported mechanically under defs/ (R12, F14-T19). Drafted by gate/tools/wave.py (F14-T11) and read by the curator before import (R13). -/

open scoped Polynomial
open Mathoverflow339137

theorem Opn.mathoverflow_339137 (P Q R : ℝ[X]) (hP: P.Monic) (hQ : Q.Monic) (hp : ∀ c ∈ P.coeffs, 0 ≤ c) (hq : ∀ c ∈ Q.coeffs, 0 ≤ c) (h : R = P * Q) (hR : IsZeroOne R) :
    IsZeroOne P ∧ IsZeroOne Q := by
  -- approach: At the first non-binary distance below the leading terms, two positive coefficients sum to one. Integrality rules out a rational split. It remains to bound positive coefficients from below.
  -- licence: CDLA-Permissive-2.0
  have pieces : ((IsZeroOne P ∧ IsZeroOne Q) ∨
          ∃ d i j : ℕ, 0 < d ∧ i + d = P.natDegree ∧ j + d = Q.natDegree ∧
            0 < P.coeff i ∧ 0 < Q.coeff j ∧ P.coeff i + Q.coeff j = 1 ∧
            IsIntegral ℤ (P.coeff i) ∧ IsIntegral ℤ (Q.coeff j) ∧
            Irrational (P.coeff i) ∧ Irrational (Q.coeff j) ∧
            (P.coeff i < 1 / 2 ∨ Q.coeff j < 1 / 2)) ∧
      ((↑(P.coeffs ∪ Q.coeffs) : Set ℝ) ⊆ Set.Ici (1 / 2)) := by
    refine ⟨?_, ?_⟩
    ·
      -- label: A complementary pair of irrational algebraic integers
      -- claim: $P,Q$ binary or $p_i+q_j=1$ with $0<\min(p_i,q_j)<1/2$
      -- The two irrational coefficients occur at the same positive
      -- distance below the leading terms of the monic factors.
      have collision : (IsZeroOne P ∧ IsZeroOne Q) ∨
          ∃ d i j : ℕ, 0 < d ∧ i + d = P.natDegree ∧ j + d = Q.natDegree ∧
            0 < P.coeff i ∧ 0 < Q.coeff j ∧ P.coeff i + Q.coeff j = 1 ∧
            IsIntegral ℤ (P.coeff i) ∧ IsIntegral ℤ (Q.coeff j) ∧
            Irrational (P.coeff i) ∧ Irrational (Q.coeff j) ∧
            (P.coeff i < 1 / 2 ∨ Q.coeff j < 1 / 2) := by sorry
      exact collision
    ·
      -- label: A uniform lower bound on the nonzero coefficients
      -- claim: $\min(\mathrm{coeffs}(P)\cup\mathrm{coeffs}(Q))\geq 1/2$
      -- For monic nonnegative factors of a binary product, bound
      -- every supported coefficient of either factor from below.
      have threshold : (↑(P.coeffs ∪ Q.coeffs) : Set ℝ) ⊆ Set.Ici (1 / 2) := by sorry
      exact threshold
  rcases pieces with ⟨done | ⟨d,i,j,_,_,_,pi,qj,_,_,_,_,_,hs⟩,bound⟩
  · exact done
  rcases hs with hi | hj
  · have mem := Polynomial.mem_coeffs_iff.mpr ⟨i, Polynomial.mem_support_iff.mpr pi.ne', rfl⟩
    exact False.elim (hi.not_ge (bound (Finset.mem_union.mpr (Or.inl mem))))
  · have mem := Polynomial.mem_coeffs_iff.mpr ⟨j, Polynomial.mem_support_iff.mpr qj.ne', rfl⟩
    exact False.elim (hj.not_ge (bound (Finset.mem_union.mpr (Or.inr mem))))
