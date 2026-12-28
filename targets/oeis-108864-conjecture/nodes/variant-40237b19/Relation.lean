-- relation: refutes
import Mathlib
import Defs.Local

open OeisA108864

theorem relation :
    (∀ N : ℕ, 0 < N → (∑ d ∈ N.properDivisors, d) ≤ N →
      ((∃ i, a i = N) ↔ N ≤ (∑ d ∈ N.properDivisors, d) + 10)) →
        ¬ (∀ n > 58, Even (a n)) := by
  intro characterization
  -- The witness 815634435 is recorded in FormalConjectures/OEIS/108864.lean
  -- (google-deepmind/formal-conjectures at 017f9f77ee75, citing A141548).
  have primeSum (p : ℕ) (hp : p.Prime) : ArithmeticFunction.sigma 1 p = 1 + p := by
    rw [ArithmeticFunction.sigma_one_apply, hp.divisors,
      Finset.sum_insert (by simpa using hp.ne_one.symm), Finset.sum_singleton]
  have sigma : ArithmeticFunction.sigma 1 815634435 = 1631268864 := by
    have mult (m n : ℕ) (hm : Nat.gcd m n = 1) :=
      (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hm
    rw [show 815634435 = 3 * (5 * (7 * (11 * (547 * 1291)))) by norm_num,
      mult _ _ (by decide), mult _ _ (by decide), mult _ _ (by decide), mult _ _ (by decide), mult _ _ (by decide),
      primeSum 3 (by decide), primeSum 5 (by decide), primeSum 7 (by decide),
      primeSum 11 (by decide), primeSum 547 (by norm_num), primeSum 1291 (by norm_num)]
    norm_num
  rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at sigma
  obtain ⟨i, hi⟩ := (characterization 815634435 (by decide) (by omega)).mpr (by omega)
  have nz : Nat.nth A i ≠ 0 := by change a i ≠ 0; omega
  have wit : A 815634435 := hi ▸ (show A (a i) from Nat.nth_mem_of_ne_zero nz)
  have rank (N : ℕ) (hN : 1155 < N) : 58 < Nat.count A N := by
    let L : List ℕ := [1,2,3,4,5,6,7,8,9,10,11,12,14,15,16,18,20,21,22,24,
      26,28,30,32,40,42,44,50,52,60,64,68,72,110,120,126,128,130,136,144,
      150,152,180,184,204,228,256,315,462,496,512,528,592,656,750,884,1012,1024,1155]
    have hL : L.Nodup := by unfold L; decide
    have hA : ∀ d ∈ L, d ≤ 1155 ∧ A d := by unfold L; decide +kernel
    have sub : L.toFinset ⊆ (Finset.range N).filter A := by
      intro x hx
      obtain ⟨le, ax⟩ := hA x (List.mem_toFinset.mp hx)
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (le.trans_lt hN), ax⟩
    rw [Nat.count_eq_card_filter_range]
    exact lt_of_lt_of_le (by rw [List.toFinset_card_of_nodup hL]; unfold L; decide)
      (Finset.card_le_card sub)
  intro h
  have ev := h (Nat.count A 815634435) (rank 815634435 (by decide))
  rw [a, Nat.nth_count wit] at ev
  exact (by decide : ¬ Even (815634435 : ℕ)) ev
