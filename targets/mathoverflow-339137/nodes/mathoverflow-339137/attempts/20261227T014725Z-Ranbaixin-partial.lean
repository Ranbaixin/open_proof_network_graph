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
  -- approach: Induct on distance from the leading term in the product convolution, leaving a disjointness question about the two supports.
  -- licence: CDLA-Permissive-2.0
  have pieces : ((∀ a b : ℕ, a < P.natDegree → a + Q.natDegree = b + P.natDegree →
          P.coeff a ≠ 0 → Q.coeff b ≠ 0 → False) → IsZeroOne P ∧ IsZeroOne Q) ∧
      (Disjoint {d : ℕ | 0 < d ∧ ∃ i : ℕ, i + d = P.natDegree ∧ P.coeff i ≠ 0}
             {d : ℕ | 0 < d ∧ ∃ j : ℕ, j + d = Q.natDegree ∧ Q.coeff j ≠ 0}) := by
    refine ⟨?_, ?_⟩
    ·
      -- label: Binary factors from disjoint degree gaps
      -- claim: $D(P)\cap D(Q)=\varnothing \Rightarrow P,Q\in\{0,1\}[X]$
      -- For monic nonnegative factors of a binary product, D records
      -- positive distances of supported exponents below the degree.
      have criterion : (∀ a b : ℕ, a < P.natDegree → a + Q.natDegree = b + P.natDegree →
          P.coeff a ≠ 0 → Q.coeff b ≠ 0 → False) → IsZeroOne P ∧ IsZeroOne Q := by sorry
      exact criterion
    ·
      -- label: Separation of the positive degree gaps
      -- claim: $D(P)\cap D(Q)=\varnothing$
      -- For monic nonnegative factors of a binary product, D records
      -- positive distances of supported exponents below the degree.
      have separate : Disjoint {d : ℕ | 0 < d ∧ ∃ i : ℕ, i + d = P.natDegree ∧ P.coeff i ≠ 0}
             {d : ℕ | 0 < d ∧ ∃ j : ℕ, j + d = Q.natDegree ∧ Q.coeff j ≠ 0} := by sorry
      exact separate
  apply pieces.1
  intro a b ha he hpa hqb
  have hd := Set.disjoint_left.mp pieces.2
  exact @hd (P.natDegree - a)
    ⟨by omega, a, by omega, hpa⟩ ⟨by omega, b, by omega, hqb⟩
