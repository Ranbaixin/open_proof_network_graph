import Mathlib
import Defs.Local
import Nodes.«variant-40237b19».Context

open OeisA108864

theorem Opn.deficiencyMembership :
    ∀ N : ℕ, 0 < N → (∑ d ∈ N.properDivisors, d) ≤ N →
      ((∃ i, a i = N) ↔ N ≤ (∑ d ∈ N.properDivisors, d) + 10) := by
  -- No greedy step can skip a proper divisor when the total is at most the budget.
  have greedy (N : ℕ) (hN : 0 < N) (hmin : 0 < ∑ d ∈ N.properDivisors, d)
      (h : (∑ d ∈ N.properDivisors, d) ≤ N) :
      perfectDeficiency N = N - ∑ d ∈ N.properDivisors, d := by
    let step (m d : ℕ) := if d ∣ N ∧ d ≤ m then m - d else m
    let S (k : ℕ) := ∑ d ∈ Finset.range k, if d ∣ N then d else 0
    have total : S N = ∑ d ∈ N.properDivisors, d := by
      unfold S
      rw [← Finset.sum_filter, Nat.filter_dvd_eq_properDivisors hN.ne']
    have budget (k : ℕ) (hk : k ≤ N) : S k ≤ N := by
      apply le_trans _ (total.le.trans h)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hk)
        (fun _ _ _ => Nat.zero_le _)
    have partials (k : ℕ) (hk : k ≤ N) : (List.range k).foldl step N = N - S k := by
      induction k with
      | zero => simp [S]
      | succ k ih =>
        have ok := budget (k+1) hk
        have next : S (k+1) = S k + (if k ∣ N then k else 0) :=
          Finset.sum_range_succ _ _
        rw [next] at ok
        rw [List.range_succ, List.foldl_append, ih (by omega), next]
        by_cases dv : k ∣ N
        · rw [if_pos dv] at ok
          have fit : k ≤ N - S k := by omega
          simp [step, dv, fit, Nat.sub_sub]
        · simp [step, dv]
    change (List.range (N+1)).foldl step N = _
    rw [List.range_succ, List.foldl_append, partials N le_rfl, total]
    simp only [List.foldl_cons, List.foldl_nil, step]
    split <;> omega
  intro N hN hsum
  by_cases h1 : N = 1
  · subst N
    have mem : A 1 := by decide
    exact iff_of_true ⟨Nat.count A 1, Nat.nth_count mem⟩ (by omega)
  have ht : 1 < N := by omega
  have pos : 0 < ∑ d ∈ N.properDivisors, d :=
    Finset.sum_pos (fun _ hd => Nat.pos_of_mem_properDivisors hd)
      (Nat.nonempty_properDivisors.mpr ht)
  have hv := greedy N (by omega) pos hsum
  constructor
  · rintro ⟨i, hi⟩
    have nz : Nat.nth A i ≠ 0 := by change a i ≠ 0; omega
    have mem : A (a i) := Nat.nth_mem_of_ne_zero nz
    rw [hi] at mem
    have le := mem.2
    omega
  · intro le
    have mem : A N := ⟨by omega, by omega⟩
    exact ⟨Nat.count A N, Nat.nth_count mem⟩
