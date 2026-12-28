import Mathlib
import Defs.Local
import Nodes.«variant-53733cdc».Context

open Nat List
open OeisA100475

-- Ranbaixin with OpenAI Codex (GPT-6).
-- Prior nonperiodicity proof and ideas of a finite rank certificate
-- and a Legendre sieve: https://github.com/veljjanoski/oeis100475-palomar
-- We determine the least uniform delay and regenerate the small ranks.
-- From 10^7 on, induction and an integral primorial estimate suffice.
-- Count positive integers up to n that escape trial division by L.
-- Generalized Legendre recursion on pairwise coprime factors.
private def wheelCount (ps : List Nat) : Nat → Nat :=
  ps.foldr (fun p prev n => bif n.ble p then n - (n-1) else prev n - prev (n / p)) id

private def wheel : List Nat :=
  [293,283,281,277,271,269,263,257,251,241,239,233,229,227,223,211,
   199,197,193,191,181,179,173,167,163,157,151,149,139,137,131,127,
   113,109,107,103,101,97,89,83,79,73,71,67,61,59,53,47,43,41,37,31,
   29,23,19,17,13,11,7,5,3,2]

private def coversSmall (p prod : Nat) : Bool :=
  (List.range (p-1)).all fun k => !((Nat.gcd (k+2) prod).beq 1)

private def checkedWheel : List Nat → Bool
  | [] => true
  | p :: ps => (decide p.Prime && p.ble 293) && (Nat.gcd p ps.prod).beq 1 &&
      (coversSmall p (p * ps.prod) && checkedWheel ps)

private theorem wheelOK : checkedWheel wheel = true := by decide +kernel

private def survivors (ps : List Nat) (n : Nat) : Finset Nat :=
  (Finset.Icc 1 n).filter fun t => Nat.Coprime t ps.prod

private theorem survivorSpec (ps : List Nat) (n t : Nat) :
    t ∈ survivors ps n ↔ (1 ≤ t ∧ t ≤ n) ∧ Nat.Coprime t ps.prod := by
  simp only [survivors, Finset.mem_filter, Finset.mem_Icc]

private theorem struckOff (p n : Nat) (ps : List Nat) (hp : 0 < p)
    (hc : Nat.Coprime p ps.prod) :
    (survivors ps (n/p)).card = ((survivors ps n).filter fun t => p ∣ t).card := by
  apply Finset.card_bij (fun x _ => x*p)
  · intro x hx
    obtain ⟨⟨lo,up⟩,cop⟩ := (survivorSpec _ _ _).mp hx
    exact Finset.mem_filter.mpr ⟨(survivorSpec _ _ _).mpr
      ⟨⟨Nat.mul_pos lo hp, (Nat.le_div_iff_mul_le hp).mp up⟩,
        Nat.coprime_mul_iff_left.mpr ⟨cop,hc⟩⟩, dvd_mul_left _ _⟩
  · intro x _ y _ h
    exact Nat.eq_of_mul_eq_mul_right hp h
  · intro t ht
    obtain ⟨mem,dvd⟩ := Finset.mem_filter.mp ht
    obtain ⟨⟨lo,up⟩,cop⟩ := (survivorSpec _ _ _).mp mem
    have mul := Nat.div_mul_cancel dvd
    refine ⟨t/p, (survivorSpec _ _ _).mpr ⟨⟨?_, Nat.div_le_div_right up⟩, ?_⟩, mul⟩
    · by_contra! bad
      have hz : t / p = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ bad)
      rw [hz, Nat.zero_mul] at mul
      omega
    · exact (Nat.coprime_mul_iff_left.mp (show Nat.Coprime (t/p*p) ps.prod by rw [mul]; exact cop)).1

private theorem smallSurvivors (p n : Nat) (ps : List Nat) (hle : n ≤ p)
    (ht : coversSmall p (p * ps.prod) = true) :
    (survivors (p::ps) n).card = n - (n-1) := by
  by_cases h : n = 0
  · subst n
    simp [survivors]
  have he : survivors (p::ps) n = {1} := by
    ext x
    rw [survivorSpec, Finset.mem_singleton]
    constructor
    · rintro ⟨⟨lo,hi⟩,cop⟩
      by_contra bad
      have hh : x-2 < p-1 := by omega
      have t := List.all_eq_true.mp ht (x-2) (List.mem_range.mpr hh)
      rw [show x-2+2=x by omega] at t
      rw [List.prod_cons] at cop
      change Nat.gcd x (p*ps.prod) = 1 at cop
      rw [cop, Nat.beq_refl, Bool.not_true] at t
      contradiction
    · rintro rfl
      exact ⟨⟨by decide,by omega⟩, Nat.coprime_one_left _⟩
  rw [he, Finset.card_singleton]
  omega

private theorem wheelCount_step (p n : Nat) (ps : List Nat) :
    wheelCount (p::ps) n =
    (bif n.ble p then n - (n-1) else wheelCount ps n - wheelCount ps (n / p)) := rfl

private theorem countSurvivors (ps : List Nat) (hok : checkedWheel ps = true) (n : Nat) :
    (survivors ps n).card = wheelCount ps n := by
  induction ps generalizing n with
  | nil => simp [survivors, wheelCount, Nat.card_Icc]
  | cons p ps ih =>
    simp only [checkedWheel, Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq] at hok
    obtain ⟨⟨⟨hp,_⟩,hc⟩,ht,ok⟩ := hok
    rw [wheelCount_step]
    cases e : n.ble p with
    | true => exact smallSurvivors _ _ _ (Nat.ble_eq.mp e) ht
    | false =>
      have eq : survivors (p::ps) n = (survivors ps n).filter (fun t => ¬p ∣ t) := by
        ext t
        simp only [survivorSpec, Finset.mem_filter, List.prod_cons, Nat.coprime_mul_iff_right]
        rw [Nat.coprime_comm (m := p) (n := t), hp.coprime_iff_not_dvd]
        tauto
      change _ = wheelCount ps n - wheelCount ps (n/p)
      rw [eq, ← ih ok, ← ih ok, struckOff p n ps hp.pos hc]
      have sum := Finset.card_filter_add_card_filter_not (s := survivors ps n) (fun t => p ∣ t)
      omega

private theorem largeSurvives (q : Nat) (hq : Nat.Prime q) (hl : 293 < q)
    (ps : List Nat) (hok : checkedWheel ps = true) : Nat.Coprime q ps.prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    simp only [checkedWheel, Bool.and_eq_true, decide_eq_true_eq, Nat.ble_eq] at hok
    obtain ⟨⟨⟨hp,hs⟩,_⟩,_,ok⟩ := hok
    rw [List.prod_cons, Nat.coprime_mul_iff_right]
    exact ⟨hq.coprime_iff_not_dvd.mpr fun h => (Nat.le_of_dvd hp.pos h).not_gt (hs.trans_lt hl), ih ok⟩

private theorem wheelBound (n : Nat) : Nat.primeCounting n ≤ 293 + wheelCount wheel n := by
  have sub : Nat.primesLE n ⊆ Finset.Icc 1 293 ∪ survivors wheel n := by
    intro p hp
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp hp
    apply Finset.mem_union.mpr
    rcases le_or_gt p 293 with l|l
    · exact .inl (Finset.mem_Icc.mpr ⟨pr.pos,l⟩)
    · exact .inr ((survivorSpec _ _ _).mpr ⟨⟨pr.pos,le⟩,largeSurvives p pr l _ wheelOK⟩)
  rw [← Nat.primesLE_card_eq_primeCounting, ← countSurvivors wheel wheelOK]
  simpa only [Nat.card_Icc, Nat.add_sub_cancel] using
    (Finset.card_le_card sub).trans (Finset.card_union_le _ _)

-- Values at internal cuts are used only after the kernel has checked
-- their two subtrees. The split keeps each closed calculation small.
private theorem joinCounts {p n u v : Nat} {ps : List Nat} (lt : p < n)
    (h : wheelCount ps n = u) (t : wheelCount ps (n/p) = v) :
    wheelCount (p::ps) n = u - v := by
  have neg : n.ble p = false := (Bool.not_eq_true _).mp fun h => lt.not_ge (Nat.ble_eq.mp h)
  rw [wheelCount_step, Bool.cond_neg neg, h, t]

private def tailMod62 : List Nat := []
private def tailMod61 : List Nat := 2 :: tailMod62
private def tailMod60 : List Nat := 3 :: tailMod61
private def tailMod59 : List Nat := 5 :: tailMod60
private def tailMod58 : List Nat := 7 :: tailMod59
private def tailMod57 : List Nat := 11 :: tailMod58
private def tailMod56 : List Nat := 13 :: tailMod57
private def tailMod55 : List Nat := 17 :: tailMod56
private def tailMod54 : List Nat := 19 :: tailMod55
private def tailMod53 : List Nat := 23 :: tailMod54
private def tailMod52 : List Nat := 29 :: tailMod53
private def tailMod51 : List Nat := 31 :: tailMod52
private def tailMod50 : List Nat := 37 :: tailMod51
private def tailMod49 : List Nat := 41 :: tailMod50
private def tailMod48 : List Nat := 43 :: tailMod49
private def tailMod47 : List Nat := 47 :: tailMod48
private def tailMod46 : List Nat := 53 :: tailMod47
private def tailMod45 : List Nat := 59 :: tailMod46
private def tailMod44 : List Nat := 61 :: tailMod45
private def tailMod43 : List Nat := 67 :: tailMod44
private def tailMod42 : List Nat := 71 :: tailMod43
private def tailMod41 : List Nat := 73 :: tailMod42
private def tailMod40 : List Nat := 79 :: tailMod41
private def tailMod39 : List Nat := 83 :: tailMod40
private def tailMod38 : List Nat := 89 :: tailMod39
private def tailMod37 : List Nat := 97 :: tailMod38
private def tailMod36 : List Nat := 101 :: tailMod37
private def tailMod35 : List Nat := 103 :: tailMod36
private def tailMod34 : List Nat := 107 :: tailMod35
private def tailMod33 : List Nat := 109 :: tailMod34
private def tailMod32 : List Nat := 113 :: tailMod33
private def tailMod31 : List Nat := 127 :: tailMod32
private def tailMod30 : List Nat := 131 :: tailMod31
private def tailMod29 : List Nat := 137 :: tailMod30
private def tailMod28 : List Nat := 139 :: tailMod29
private def tailMod27 : List Nat := 149 :: tailMod28
private def tailMod26 : List Nat := 151 :: tailMod27
private def tailMod25 : List Nat := 157 :: tailMod26
private def tailMod24 : List Nat := 163 :: tailMod25
private def tailMod23 : List Nat := 167 :: tailMod24
private def tailMod22 : List Nat := 173 :: tailMod23
private def tailMod21 : List Nat := 179 :: tailMod22
private def tailMod20 : List Nat := 181 :: tailMod21
private def tailMod19 : List Nat := 191 :: tailMod20
private def tailMod18 : List Nat := 193 :: tailMod19
private def tailMod17 : List Nat := 197 :: tailMod18
private def tailMod16 : List Nat := 199 :: tailMod17
private def tailMod15 : List Nat := 211 :: tailMod16
private def tailMod14 : List Nat := 223 :: tailMod15
private def tailMod13 : List Nat := 227 :: tailMod14
private def tailMod12 : List Nat := 229 :: tailMod13
private def tailMod11 : List Nat := 233 :: tailMod12
private def tailMod10 : List Nat := 239 :: tailMod11
private def tailMod9 : List Nat := 241 :: tailMod10
private def tailMod8 : List Nat := 251 :: tailMod9
private def tailMod7 : List Nat := 257 :: tailMod8
private def tailMod6 : List Nat := 263 :: tailMod7
private def tailMod5 : List Nat := 269 :: tailMod6
private def tailMod4 : List Nat := 271 :: tailMod5
private def tailMod3 : List Nat := 277 :: tailMod4
private def tailMod2 : List Nat := 281 :: tailMod3
private def tailMod1 : List Nat := 283 :: tailMod2

private theorem countAt9_100000 : wheelCount tailMod9 100000 = 9694 := by decide +kernel

private theorem countAt9_398 : wheelCount tailMod9 398 = 26 := by decide +kernel

private theorem countAt8_100000 : wheelCount tailMod8 100000 = 9668 :=
  @joinCounts 251 100000 9694 26 tailMod9 (by decide) countAt9_100000 countAt9_398

private theorem countAt8_389 : wheelCount tailMod8 389 = 24 := by decide +kernel

private theorem countAt7_100000 : wheelCount tailMod7 100000 = 9644 :=
  @joinCounts 257 100000 9668 24 tailMod8 (by decide) countAt8_100000 countAt8_389

private theorem countAt7_380 : wheelCount tailMod7 380 = 21 := by decide +kernel

private theorem countAt6_100000 : wheelCount tailMod6 100000 = 9623 :=
  @joinCounts 263 100000 9644 21 tailMod7 (by decide) countAt7_100000 countAt7_380

private theorem countAt6_371 : wheelCount tailMod6 371 = 18 := by decide +kernel

private theorem countAt5_100000 : wheelCount tailMod5 100000 = 9605 :=
  @joinCounts 269 100000 9623 18 tailMod6 (by decide) countAt6_100000 countAt6_371

private theorem countAt5_369 : wheelCount tailMod5 369 = 17 := by decide +kernel

private theorem countAt4_100000 : wheelCount tailMod4 100000 = 9588 :=
  @joinCounts 271 100000 9605 17 tailMod5 (by decide) countAt5_100000 countAt5_369

private theorem countAt4_361 : wheelCount tailMod4 361 = 15 := by decide +kernel

private theorem countAt3_100000 : wheelCount tailMod3 100000 = 9573 :=
  @joinCounts 277 100000 9588 15 tailMod4 (by decide) countAt4_100000 countAt4_361

private theorem countAt3_355 : wheelCount tailMod3 355 = 13 := by decide +kernel

private theorem countAt2_100000 : wheelCount tailMod2 100000 = 9560 :=
  @joinCounts 281 100000 9573 13 tailMod3 (by decide) countAt3_100000 countAt3_355

private theorem countAt2_353 : wheelCount tailMod2 353 = 12 := by decide +kernel

private theorem countAt1_100000 : wheelCount tailMod1 100000 = 9548 :=
  @joinCounts 283 100000 9560 12 tailMod2 (by decide) countAt2_100000 countAt2_353

private theorem countAt1_341 : wheelCount tailMod1 341 = 8 := by decide +kernel

private theorem countAt0_100000 : wheelCount wheel 100000 = 9540 :=
  @joinCounts 293 100000 9548 8 tailMod1 (by decide) countAt1_100000 countAt1_341

private theorem countAt43_1000000 : wheelCount tailMod43 1000000 = 129852 := by decide +kernel

private theorem countAt43_14084 : wheelCount tailMod43 14084 = 1776 := by decide +kernel

private theorem countAt42_1000000 : wheelCount tailMod42 1000000 = 128076 :=
  @joinCounts 71 1000000 129852 1776 tailMod43 (by decide) countAt43_1000000 countAt43_14084

private theorem countAt42_13698 : wheelCount tailMod42 13698 = 1701 := by decide +kernel

private theorem countAt41_1000000 : wheelCount tailMod41 1000000 = 126375 :=
  @joinCounts 73 1000000 128076 1701 tailMod42 (by decide) countAt42_1000000 countAt42_13698

private theorem countAt41_12658 : wheelCount tailMod41 12658 = 1554 := by decide +kernel

private theorem countAt40_1000000 : wheelCount tailMod40 1000000 = 124821 :=
  @joinCounts 79 1000000 126375 1554 tailMod41 (by decide) countAt41_1000000 countAt41_12658

private theorem countAt40_12048 : wheelCount tailMod40 12048 = 1461 := by decide +kernel

private theorem countAt39_1000000 : wheelCount tailMod39 1000000 = 123360 :=
  @joinCounts 83 1000000 124821 1461 tailMod40 (by decide) countAt40_1000000 countAt40_12048

private theorem countAt39_11235 : wheelCount tailMod39 11235 = 1355 := by decide +kernel

private theorem countAt38_1000000 : wheelCount tailMod38 1000000 = 122005 :=
  @joinCounts 89 1000000 123360 1355 tailMod39 (by decide) countAt39_1000000 countAt39_11235

private theorem countAt38_10309 : wheelCount tailMod38 10309 = 1245 := by decide +kernel

private theorem countAt37_1000000 : wheelCount tailMod37 1000000 = 120760 :=
  @joinCounts 97 1000000 122005 1245 tailMod38 (by decide) countAt38_1000000 countAt38_10309

private theorem countAt37_9900 : wheelCount tailMod37 9900 = 1196 := by decide +kernel

private theorem countAt36_1000000 : wheelCount tailMod36 1000000 = 119564 :=
  @joinCounts 101 1000000 120760 1196 tailMod37 (by decide) countAt37_1000000 countAt37_9900

private theorem countAt36_9708 : wheelCount tailMod36 9708 = 1172 := by decide +kernel

private theorem countAt35_1000000 : wheelCount tailMod35 1000000 = 118392 :=
  @joinCounts 103 1000000 119564 1172 tailMod36 (by decide) countAt36_1000000 countAt36_9708

private theorem countAt35_9345 : wheelCount tailMod35 9345 = 1131 := by decide +kernel

private theorem countAt34_1000000 : wheelCount tailMod34 1000000 = 117261 :=
  @joinCounts 107 1000000 118392 1131 tailMod35 (by decide) countAt35_1000000 countAt35_9345

private theorem countAt34_9174 : wheelCount tailMod34 9174 = 1110 := by decide +kernel

private theorem countAt33_1000000 : wheelCount tailMod33 1000000 = 116151 :=
  @joinCounts 109 1000000 117261 1110 tailMod34 (by decide) countAt34_1000000 countAt34_9174

private theorem countAt33_8849 : wheelCount tailMod33 8849 = 1075 := by decide +kernel

private theorem countAt32_1000000 : wheelCount tailMod32 1000000 = 115076 :=
  @joinCounts 113 1000000 116151 1075 tailMod33 (by decide) countAt33_1000000 countAt33_8849

private theorem countAt32_7874 : wheelCount tailMod32 7874 = 965 := by decide +kernel

private theorem countAt31_1000000 : wheelCount tailMod31 1000000 = 114111 :=
  @joinCounts 127 1000000 115076 965 tailMod32 (by decide) countAt32_1000000 countAt32_7874

private theorem countAt31_7633 : wheelCount tailMod31 7633 = 938 := by decide +kernel

private theorem countAt30_1000000 : wheelCount tailMod30 1000000 = 113173 :=
  @joinCounts 131 1000000 114111 938 tailMod31 (by decide) countAt31_1000000 countAt31_7633

private theorem countAt30_7299 : wheelCount tailMod30 7299 = 899 := by decide +kernel

private theorem countAt29_1000000 : wheelCount tailMod29 1000000 = 112274 :=
  @joinCounts 137 1000000 113173 899 tailMod30 (by decide) countAt30_1000000 countAt30_7299

private theorem countAt29_7194 : wheelCount tailMod29 7194 = 887 := by decide +kernel

private theorem countAt28_1000000 : wheelCount tailMod28 1000000 = 111387 :=
  @joinCounts 139 1000000 112274 887 tailMod29 (by decide) countAt29_1000000 countAt29_7194

private theorem countAt28_6711 : wheelCount tailMod28 6711 = 833 := by decide +kernel

private theorem countAt27_1000000 : wheelCount tailMod27 1000000 = 110554 :=
  @joinCounts 149 1000000 111387 833 tailMod28 (by decide) countAt28_1000000 countAt28_6711

private theorem countAt27_6622 : wheelCount tailMod27 6622 = 821 := by decide +kernel

private theorem countAt26_1000000 : wheelCount tailMod26 1000000 = 109733 :=
  @joinCounts 151 1000000 110554 821 tailMod27 (by decide) countAt27_1000000 countAt27_6622

private theorem countAt26_6369 : wheelCount tailMod26 6369 = 795 := by decide +kernel

private theorem countAt25_1000000 : wheelCount tailMod25 1000000 = 108938 :=
  @joinCounts 157 1000000 109733 795 tailMod26 (by decide) countAt26_1000000 countAt26_6369

private theorem countAt25_6134 : wheelCount tailMod25 6134 = 764 := by decide +kernel

private theorem countAt24_1000000 : wheelCount tailMod24 1000000 = 108174 :=
  @joinCounts 163 1000000 108938 764 tailMod25 (by decide) countAt25_1000000 countAt25_6134

private theorem countAt24_5988 : wheelCount tailMod24 5988 = 746 := by decide +kernel

private theorem countAt23_1000000 : wheelCount tailMod23 1000000 = 107428 :=
  @joinCounts 167 1000000 108174 746 tailMod24 (by decide) countAt24_1000000 countAt24_5988

private theorem countAt23_5780 : wheelCount tailMod23 5780 = 720 := by decide +kernel

private theorem countAt22_1000000 : wheelCount tailMod22 1000000 = 106708 :=
  @joinCounts 173 1000000 107428 720 tailMod23 (by decide) countAt23_1000000 countAt23_5780

private theorem countAt22_5586 : wheelCount tailMod22 5586 = 698 := by decide +kernel

private theorem countAt21_1000000 : wheelCount tailMod21 1000000 = 106010 :=
  @joinCounts 179 1000000 106708 698 tailMod22 (by decide) countAt22_1000000 countAt22_5586

private theorem countAt21_5524 : wheelCount tailMod21 5524 = 690 := by decide +kernel

private theorem countAt20_1000000 : wheelCount tailMod20 1000000 = 105320 :=
  @joinCounts 181 1000000 106010 690 tailMod21 (by decide) countAt21_1000000 countAt21_5524

private theorem countAt20_5235 : wheelCount tailMod20 5235 = 655 := by decide +kernel

private theorem countAt19_1000000 : wheelCount tailMod19 1000000 = 104665 :=
  @joinCounts 191 1000000 105320 655 tailMod20 (by decide) countAt20_1000000 countAt20_5235

private theorem countAt19_5181 : wheelCount tailMod19 5181 = 648 := by decide +kernel

private theorem countAt18_1000000 : wheelCount tailMod18 1000000 = 104017 :=
  @joinCounts 193 1000000 104665 648 tailMod19 (by decide) countAt19_1000000 countAt19_5181

private theorem countAt18_5076 : wheelCount tailMod18 5076 = 634 := by decide +kernel

private theorem countAt17_1000000 : wheelCount tailMod17 1000000 = 103383 :=
  @joinCounts 197 1000000 104017 634 tailMod18 (by decide) countAt18_1000000 countAt18_5076

private theorem countAt17_5025 : wheelCount tailMod17 5025 = 630 := by decide +kernel

private theorem countAt16_1000000 : wheelCount tailMod16 1000000 = 102753 :=
  @joinCounts 199 1000000 103383 630 tailMod17 (by decide) countAt17_1000000 countAt17_5025

private theorem countAt16_4739 : wheelCount tailMod16 4739 = 594 := by decide +kernel

private theorem countAt15_1000000 : wheelCount tailMod15 1000000 = 102159 :=
  @joinCounts 211 1000000 102753 594 tailMod16 (by decide) countAt16_1000000 countAt16_4739

private theorem countAt15_4484 : wheelCount tailMod15 4484 = 563 := by decide +kernel

private theorem countAt14_1000000 : wheelCount tailMod14 1000000 = 101596 :=
  @joinCounts 223 1000000 102159 563 tailMod15 (by decide) countAt15_1000000 countAt15_4484

private theorem countAt14_4405 : wheelCount tailMod14 4405 = 552 := by decide +kernel

private theorem countAt13_1000000 : wheelCount tailMod13 1000000 = 101044 :=
  @joinCounts 227 1000000 101596 552 tailMod14 (by decide) countAt14_1000000 countAt14_4405

private theorem countAt13_4366 : wheelCount tailMod13 4366 = 548 := by decide +kernel

private theorem countAt12_1000000 : wheelCount tailMod12 1000000 = 100496 :=
  @joinCounts 229 1000000 101044 548 tailMod13 (by decide) countAt13_1000000 countAt13_4366

private theorem countAt12_4291 : wheelCount tailMod12 4291 = 540 := by decide +kernel

private theorem countAt11_1000000 : wheelCount tailMod11 1000000 = 99956 :=
  @joinCounts 233 1000000 100496 540 tailMod12 (by decide) countAt12_1000000 countAt12_4291

private theorem countAt11_4184 : wheelCount tailMod11 4184 = 524 := by decide +kernel

private theorem countAt10_1000000 : wheelCount tailMod10 1000000 = 99432 :=
  @joinCounts 239 1000000 99956 524 tailMod11 (by decide) countAt11_1000000 countAt11_4184

private theorem countAt10_4149 : wheelCount tailMod10 4149 = 519 := by decide +kernel

private theorem countAt9_1000000 : wheelCount tailMod9 1000000 = 98913 :=
  @joinCounts 241 1000000 99432 519 tailMod10 (by decide) countAt10_1000000 countAt10_4149

private theorem countAt9_3984 : wheelCount tailMod9 3984 = 497 := by decide +kernel

private theorem countAt8_1000000 : wheelCount tailMod8 1000000 = 98416 :=
  @joinCounts 251 1000000 98913 497 tailMod9 (by decide) countAt9_1000000 countAt9_3984

private theorem countAt8_3891 : wheelCount tailMod8 3891 = 486 := by decide +kernel

private theorem countAt7_1000000 : wheelCount tailMod7 1000000 = 97930 :=
  @joinCounts 257 1000000 98416 486 tailMod8 (by decide) countAt8_1000000 countAt8_3891

private theorem countAt7_3802 : wheelCount tailMod7 3802 = 474 := by decide +kernel

private theorem countAt6_1000000 : wheelCount tailMod6 1000000 = 97456 :=
  @joinCounts 263 1000000 97930 474 tailMod7 (by decide) countAt7_1000000 countAt7_3802

private theorem countAt6_3717 : wheelCount tailMod6 3717 = 463 := by decide +kernel

private theorem countAt5_1000000 : wheelCount tailMod5 1000000 = 96993 :=
  @joinCounts 269 1000000 97456 463 tailMod6 (by decide) countAt6_1000000 countAt6_3717

private theorem countAt5_3690 : wheelCount tailMod5 3690 = 458 := by decide +kernel

private theorem countAt4_1000000 : wheelCount tailMod4 1000000 = 96535 :=
  @joinCounts 271 1000000 96993 458 tailMod5 (by decide) countAt5_1000000 countAt5_3690

private theorem countAt4_3610 : wheelCount tailMod4 3610 = 447 := by decide +kernel

private theorem countAt3_1000000 : wheelCount tailMod3 1000000 = 96088 :=
  @joinCounts 277 1000000 96535 447 tailMod4 (by decide) countAt4_1000000 countAt4_3610

private theorem countAt3_3558 : wheelCount tailMod3 3558 = 440 := by decide +kernel

private theorem countAt2_1000000 : wheelCount tailMod2 1000000 = 95648 :=
  @joinCounts 281 1000000 96088 440 tailMod3 (by decide) countAt3_1000000 countAt3_3558

private theorem countAt2_3533 : wheelCount tailMod2 3533 = 435 := by decide +kernel

private theorem countAt1_1000000 : wheelCount tailMod1 1000000 = 95213 :=
  @joinCounts 283 1000000 95648 435 tailMod2 (by decide) countAt2_1000000 countAt2_3533

private theorem countAt1_3412 : wheelCount tailMod1 3412 = 419 := by decide +kernel

private theorem countAt0_1000000 : wheelCount wheel 1000000 = 94794 :=
  @joinCounts 293 1000000 95213 419 tailMod1 (by decide) countAt1_1000000 countAt1_3412

private theorem countAt48_10000000 : wheelCount tailMod48 10000000 = 1417128 := by decide +kernel

private theorem countAt48_212765 : wheelCount tailMod48 212765 = 30206 := by decide +kernel

private theorem countAt47_10000000 : wheelCount tailMod47 10000000 = 1386922 :=
  @joinCounts 47 10000000 1417128 30206 tailMod48 (by decide) countAt48_10000000 countAt48_212765

private theorem countAt47_188679 : wheelCount tailMod47 188679 = 26229 := by decide +kernel

private theorem countAt46_10000000 : wheelCount tailMod46 10000000 = 1360693 :=
  @joinCounts 53 10000000 1386922 26229 tailMod47 (by decide) countAt47_10000000 countAt47_188679

private theorem countAt46_169491 : wheelCount tailMod46 169491 = 23124 := by decide +kernel

private theorem countAt45_10000000 : wheelCount tailMod45 10000000 = 1337569 :=
  @joinCounts 59 10000000 1360693 23124 tailMod46 (by decide) countAt46_10000000 countAt46_169491

private theorem countAt45_163934 : wheelCount tailMod45 163934 = 21976 := by decide +kernel

private theorem countAt44_10000000 : wheelCount tailMod44 10000000 = 1315593 :=
  @joinCounts 61 10000000 1337569 21976 tailMod45 (by decide) countAt45_10000000 countAt45_163934

private theorem countAt44_149253 : wheelCount tailMod44 149253 = 19656 := by decide +kernel

private theorem countAt43_10000000 : wheelCount tailMod43 10000000 = 1295937 :=
  @joinCounts 67 10000000 1315593 19656 tailMod44 (by decide) countAt44_10000000 countAt44_149253

private theorem countAt43_140845 : wheelCount tailMod43 140845 = 18250 := by decide +kernel

private theorem countAt42_10000000 : wheelCount tailMod42 10000000 = 1277687 :=
  @joinCounts 71 10000000 1295937 18250 tailMod43 (by decide) countAt43_10000000 countAt43_140845

private theorem countAt42_136986 : wheelCount tailMod42 136986 = 17468 := by decide +kernel

private theorem countAt41_10000000 : wheelCount tailMod41 10000000 = 1260219 :=
  @joinCounts 73 10000000 1277687 17468 tailMod42 (by decide) countAt42_10000000 countAt42_136986

private theorem countAt41_126582 : wheelCount tailMod41 126582 = 15872 := by decide +kernel

private theorem countAt40_10000000 : wheelCount tailMod40 10000000 = 1244347 :=
  @joinCounts 79 10000000 1260219 15872 tailMod41 (by decide) countAt41_10000000 countAt41_126582

private theorem countAt40_120481 : wheelCount tailMod40 120481 = 14877 := by decide +kernel

private theorem countAt39_10000000 : wheelCount tailMod39 10000000 = 1229470 :=
  @joinCounts 83 10000000 1244347 14877 tailMod40 (by decide) countAt40_10000000 countAt40_120481

private theorem countAt39_112359 : wheelCount tailMod39 112359 = 13669 := by decide +kernel

private theorem countAt38_10000000 : wheelCount tailMod38 10000000 = 1215801 :=
  @joinCounts 89 10000000 1229470 13669 tailMod39 (by decide) countAt39_10000000 countAt39_112359

private theorem countAt38_103092 : wheelCount tailMod38 103092 = 12359 := by decide +kernel

private theorem countAt37_10000000 : wheelCount tailMod37 10000000 = 1203442 :=
  @joinCounts 97 10000000 1215801 12359 tailMod38 (by decide) countAt38_10000000 countAt38_103092

private theorem countAt37_99009 : wheelCount tailMod37 99009 = 11711 := by decide +kernel

private theorem countAt36_10000000 : wheelCount tailMod36 10000000 = 1191731 :=
  @joinCounts 101 10000000 1203442 11711 tailMod37 (by decide) countAt37_10000000 countAt37_99009

private theorem countAt36_97087 : wheelCount tailMod36 97087 = 11345 := by decide +kernel

private theorem countAt35_10000000 : wheelCount tailMod35 10000000 = 1180386 :=
  @joinCounts 103 10000000 1191731 11345 tailMod36 (by decide) countAt36_10000000 countAt36_97087

private theorem countAt35_93457 : wheelCount tailMod35 93457 = 10780 := by decide +kernel

private theorem countAt34_10000000 : wheelCount tailMod34 10000000 = 1169606 :=
  @joinCounts 107 10000000 1180386 10780 tailMod35 (by decide) countAt35_10000000 countAt35_93457

private theorem countAt34_91743 : wheelCount tailMod34 91743 = 10452 := by decide +kernel

private theorem countAt33_10000000 : wheelCount tailMod33 10000000 = 1159154 :=
  @joinCounts 109 10000000 1169606 10452 tailMod34 (by decide) countAt34_10000000 countAt34_91743

private theorem countAt33_88495 : wheelCount tailMod33 88495 = 9956 := by decide +kernel

private theorem countAt32_10000000 : wheelCount tailMod32 10000000 = 1149198 :=
  @joinCounts 113 10000000 1159154 9956 tailMod33 (by decide) countAt33_10000000 countAt33_88495

private theorem countAt32_78740 : wheelCount tailMod32 78740 = 8749 := by decide +kernel

private theorem countAt31_10000000 : wheelCount tailMod31 10000000 = 1140449 :=
  @joinCounts 127 10000000 1149198 8749 tailMod32 (by decide) countAt32_10000000 countAt32_78740

private theorem countAt31_76335 : wheelCount tailMod31 76335 = 8399 := by decide +kernel

private theorem countAt30_10000000 : wheelCount tailMod30 10000000 = 1132050 :=
  @joinCounts 131 10000000 1140449 8399 tailMod31 (by decide) countAt31_10000000 countAt31_76335

private theorem countAt30_72992 : wheelCount tailMod30 72992 = 7957 := by decide +kernel

private theorem countAt29_10000000 : wheelCount tailMod29 10000000 = 1124093 :=
  @joinCounts 137 10000000 1132050 7957 tailMod30 (by decide) countAt30_10000000 countAt30_72992

private theorem countAt29_71942 : wheelCount tailMod29 71942 = 7769 := by decide +kernel

private theorem countAt28_10000000 : wheelCount tailMod28 10000000 = 1116324 :=
  @joinCounts 139 10000000 1124093 7769 tailMod29 (by decide) countAt29_10000000 countAt29_71942

private theorem countAt28_67114 : wheelCount tailMod28 67114 = 7182 := by decide +kernel

private theorem countAt27_10000000 : wheelCount tailMod27 10000000 = 1109142 :=
  @joinCounts 149 10000000 1116324 7182 tailMod28 (by decide) countAt28_10000000 countAt28_67114

private theorem countAt27_66225 : wheelCount tailMod27 66225 = 7035 := by decide +kernel

private theorem countAt26_10000000 : wheelCount tailMod26 10000000 = 1102107 :=
  @joinCounts 151 10000000 1109142 7035 tailMod27 (by decide) countAt27_10000000 countAt27_66225

private theorem countAt26_63694 : wheelCount tailMod26 63694 = 6725 := by decide +kernel

private theorem countAt25_10000000 : wheelCount tailMod25 10000000 = 1095382 :=
  @joinCounts 157 10000000 1102107 6725 tailMod26 (by decide) countAt26_10000000 countAt26_63694

private theorem countAt25_61349 : wheelCount tailMod25 61349 = 6433 := by decide +kernel

private theorem countAt24_10000000 : wheelCount tailMod24 10000000 = 1088949 :=
  @joinCounts 163 10000000 1095382 6433 tailMod25 (by decide) countAt25_10000000 countAt25_61349

private theorem countAt24_59880 : wheelCount tailMod24 59880 = 6249 := by decide +kernel

private theorem countAt23_10000000 : wheelCount tailMod23 10000000 = 1082700 :=
  @joinCounts 167 10000000 1088949 6249 tailMod24 (by decide) countAt24_10000000 countAt24_59880

private theorem countAt23_57803 : wheelCount tailMod23 57803 = 6007 := by decide +kernel

private theorem countAt22_10000000 : wheelCount tailMod22 10000000 = 1076693 :=
  @joinCounts 173 10000000 1082700 6007 tailMod23 (by decide) countAt23_10000000 countAt23_57803

private theorem countAt22_55865 : wheelCount tailMod22 55865 = 5772 := by decide +kernel

private theorem countAt21_10000000 : wheelCount tailMod21 10000000 = 1070921 :=
  @joinCounts 179 10000000 1076693 5772 tailMod22 (by decide) countAt22_10000000 countAt22_55865

private theorem countAt21_55248 : wheelCount tailMod21 55248 = 5685 := by decide +kernel

private theorem countAt20_10000000 : wheelCount tailMod20 10000000 = 1065236 :=
  @joinCounts 181 10000000 1070921 5685 tailMod21 (by decide) countAt21_10000000 countAt21_55248

private theorem countAt20_52356 : wheelCount tailMod20 52356 = 5375 := by decide +kernel

private theorem countAt19_10000000 : wheelCount tailMod19 10000000 = 1059861 :=
  @joinCounts 191 10000000 1065236 5375 tailMod20 (by decide) countAt20_10000000 countAt20_52356

private theorem countAt19_51813 : wheelCount tailMod19 51813 = 5304 := by decide +kernel

private theorem countAt18_10000000 : wheelCount tailMod18 10000000 = 1054557 :=
  @joinCounts 193 10000000 1059861 5304 tailMod19 (by decide) countAt19_10000000 countAt19_51813

private theorem countAt18_50761 : wheelCount tailMod18 50761 = 5185 := by decide +kernel

private theorem countAt17_10000000 : wheelCount tailMod17 10000000 = 1049372 :=
  @joinCounts 197 10000000 1054557 5185 tailMod18 (by decide) countAt18_10000000 countAt18_50761

private theorem countAt17_50251 : wheelCount tailMod17 50251 = 5128 := by decide +kernel

private theorem countAt16_10000000 : wheelCount tailMod16 10000000 = 1044244 :=
  @joinCounts 199 10000000 1049372 5128 tailMod17 (by decide) countAt17_10000000 countAt17_50251

private theorem countAt16_47393 : wheelCount tailMod16 47393 = 4844 := by decide +kernel

private theorem countAt15_10000000 : wheelCount tailMod15 10000000 = 1039400 :=
  @joinCounts 211 10000000 1044244 4844 tailMod16 (by decide) countAt16_10000000 countAt16_47393

private theorem countAt15_44843 : wheelCount tailMod15 44843 = 4614 := by decide +kernel

private theorem countAt14_10000000 : wheelCount tailMod14 10000000 = 1034786 :=
  @joinCounts 223 10000000 1039400 4614 tailMod15 (by decide) countAt15_10000000 countAt15_44843

private theorem countAt14_44052 : wheelCount tailMod14 44052 = 4537 := by decide +kernel

private theorem countAt13_10000000 : wheelCount tailMod13 10000000 = 1030249 :=
  @joinCounts 227 10000000 1034786 4537 tailMod14 (by decide) countAt14_10000000 countAt14_44052

private theorem countAt13_43668 : wheelCount tailMod13 43668 = 4502 := by decide +kernel

private theorem countAt12_10000000 : wheelCount tailMod12 10000000 = 1025747 :=
  @joinCounts 229 10000000 1030249 4502 tailMod13 (by decide) countAt13_10000000 countAt13_43668

private theorem countAt12_42918 : wheelCount tailMod12 42918 = 4436 := by decide +kernel

private theorem countAt11_10000000 : wheelCount tailMod11 10000000 = 1021311 :=
  @joinCounts 233 10000000 1025747 4436 tailMod12 (by decide) countAt12_10000000 countAt12_42918

private theorem countAt11_41841 : wheelCount tailMod11 41841 = 4322 := by decide +kernel

private theorem countAt10_10000000 : wheelCount tailMod10 10000000 = 1016989 :=
  @joinCounts 239 10000000 1021311 4322 tailMod11 (by decide) countAt11_10000000 countAt11_41841

private theorem countAt10_41493 : wheelCount tailMod10 41493 = 4288 := by decide +kernel

private theorem countAt9_10000000 : wheelCount tailMod9 10000000 = 1012701 :=
  @joinCounts 241 10000000 1016989 4288 tailMod10 (by decide) countAt10_10000000 countAt10_41493

private theorem countAt9_39840 : wheelCount tailMod9 39840 = 4135 := by decide +kernel

private theorem countAt8_10000000 : wheelCount tailMod8 10000000 = 1008566 :=
  @joinCounts 251 10000000 1012701 4135 tailMod9 (by decide) countAt9_10000000 countAt9_39840

private theorem countAt8_38910 : wheelCount tailMod8 38910 = 4045 := by decide +kernel

private theorem countAt7_10000000 : wheelCount tailMod7 10000000 = 1004521 :=
  @joinCounts 257 10000000 1008566 4045 tailMod8 (by decide) countAt8_10000000 countAt8_38910

private theorem countAt7_38022 : wheelCount tailMod7 38022 = 3964 := by decide +kernel

private theorem countAt6_10000000 : wheelCount tailMod6 10000000 = 1000557 :=
  @joinCounts 263 10000000 1004521 3964 tailMod7 (by decide) countAt7_10000000 countAt7_38022

private theorem countAt6_37174 : wheelCount tailMod6 37174 = 3883 := by decide +kernel

private theorem countAt5_10000000 : wheelCount tailMod5 10000000 = 996674 :=
  @joinCounts 269 10000000 1000557 3883 tailMod6 (by decide) countAt6_10000000 countAt6_37174

private theorem countAt5_36900 : wheelCount tailMod5 36900 = 3856 := by decide +kernel

private theorem countAt4_10000000 : wheelCount tailMod4 10000000 = 992818 :=
  @joinCounts 271 10000000 996674 3856 tailMod5 (by decide) countAt5_10000000 countAt5_36900

private theorem countAt4_36101 : wheelCount tailMod4 36101 = 3777 := by decide +kernel

private theorem countAt3_10000000 : wheelCount tailMod3 10000000 = 989041 :=
  @joinCounts 277 10000000 992818 3777 tailMod4 (by decide) countAt4_10000000 countAt4_36101

private theorem countAt3_35587 : wheelCount tailMod3 35587 = 3730 := by decide +kernel

private theorem countAt2_10000000 : wheelCount tailMod2 10000000 = 985311 :=
  @joinCounts 281 10000000 989041 3730 tailMod3 (by decide) countAt3_10000000 countAt3_35587

private theorem countAt2_35335 : wheelCount tailMod2 35335 = 3705 := by decide +kernel

private theorem countAt1_10000000 : wheelCount tailMod1 10000000 = 981606 :=
  @joinCounts 283 10000000 985311 3705 tailMod2 (by decide) countAt2_10000000 countAt2_35335

private theorem countAt1_34129 : wheelCount tailMod1 34129 = 3587 := by decide +kernel

private theorem countAt0_10000000 : wheelCount wheel 10000000 = 978019 :=
  @joinCounts 293 10000000 981606 3587 tailMod1 (by decide) countAt1_10000000 countAt1_34129

private theorem wheel5 : wheelCount wheel 100000 = 9540 := countAt0_100000

private theorem wheel6 : wheelCount wheel 1000000 = 94794 := countAt0_1000000

private theorem wheel7 : wheelCount wheel 10000000 = 978019 := countAt0_10000000

-- If at least n primes were at most 10n, but fewer than n/10 at
-- most n, then the large primes alone would exceed the primorial
-- bound. Taking tenth powers keeps the estimate entirely integral.
private theorem nextDecade (n : Nat) (hn : 10^7 ≤ n) (hc : 10 * Nat.primeCounting n < n) :
    Nat.primeCounting (n*10) < n := by
  by_contra! bad
  let S := Nat.primesLE (n*10) \ Nat.primesLE n
  have hsize : S.card * 10 ≥ 9 * n := by
    dsimp [S]
    rw [Finset.card_sdiff_of_subset (Nat.primesLE_mono (by omega)),
      Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting]
    omega
  have sub : S ⊆ Nat.primesLE (n*10) := Finset.sdiff_subset
  have bound : n ^ S.card ≤ 4 ^ (n*10) := by
    calc
      n ^ S.card = ∏ _p ∈ S, n := by rw [Finset.prod_const]
      _ ≤ ∏ p ∈ S, p := by
        apply Finset.prod_le_prod' (fun p hp => ?_)
        obtain ⟨h1,h2⟩ := Finset.mem_sdiff.mp hp
        have pr := (Nat.mem_primesLE.mp h1).2
        exact (lt_of_not_ge (fun he => h2 (Nat.mem_primesLE.mpr ⟨he,pr⟩))).le
      _ ≤ ∏ p ∈ Nat.primesLE (n*10), p := by
        exact Finset.prod_le_prod_of_subset_of_one_le sub (fun _ _ => Nat.zero_le _)
          (fun p h _ => (Nat.mem_primesLE.mp h).2.pos)
      _ ≤ 4 ^ (n*10) := primorial_le_four_pow (n*10)
  have pos : n > 0 := by omega
  have gap : (4:Nat)^100 < n^9 :=
    lt_of_lt_of_le (by decide : (4:Nat)^100 < (10^7)^9) (Nat.pow_le_pow_left hn 9)
  have fail : (4:Nat)^(100*n) < 4^(100*n) := by
    calc
      (4:Nat)^(100*n) = (4^100)^n := pow_mul _ _ _
      _ < (n^9)^n := Nat.pow_lt_pow_left gap pos.ne'
      _ = n^(9*n) := (pow_mul _ _ _).symm
      _ ≤ n^(S.card*10) := Nat.pow_le_pow_right pos hsize
      _ = (n^S.card)^10 := pow_mul _ _ _
      _ ≤ (4^(n*10))^10 := Nat.pow_le_pow_left bound 10
      _ = 4^(100*n) := by rw [← pow_mul, show n*10*10 = 100*n by omega]
  exact (Nat.lt_irrefl _) fail

private theorem countFromThreeDecades
    (base5 : wheelCount wheel 100000 = 9540) (base6 : wheelCount wheel 1000000 = 94794)
    (base7 : wheelCount wheel 10000000 = 978019) (k : Nat) : Nat.primeCounting (10^(k+5)) < 10^(k+4) := by
  have h0 : Nat.primeCounting 100000 < 10000 := by
    have h := wheelBound 100000
    rw [base5] at h
    omega
  have h1 : Nat.primeCounting 1000000 < 100000 := by
    have h := wheelBound 1000000
    rw [base6] at h
    omega
  have h2 : Nat.primeCounting 10000000 < 1000000 := by
    have h := wheelBound 10000000
    rw [base7] at h
    omega
  cases k with
  | zero => exact h0
  | succ k =>
    cases k with
    | zero => exact h1
    | succ k =>
      induction k with
      | zero => exact h2
      | succ k ih =>
        change Nat.primeCounting (10^(k+7+1)) < 10^(k+7)
        rw [pow_succ]
        apply nextDecade _ (Nat.pow_le_pow_right (by decide) (by omega))
        change Nat.primeCounting (10^(k+7)) < 10^(k+6) at ih
        calc
          10 * Nat.primeCounting (10^(k+7)) < 10 * 10^(k+6) :=
            Nat.mul_lt_mul_of_pos_left ih (by decide)
          _ = 10^(k+7) := (pow_succ' 10 (k+6)).symm

-- The table assigns a four-bit rank to each positive index below
-- 1230. The verified sweep certifies the ranks against the primes,
-- including a decrease of one at each step up to the escape level.
private def heightAt (i : Nat) : Nat :=
  bif i.blt 1230 then Nat.land (Nat.shiftRight 7789102300740511726041906180721209165526192570267114158861568877304712530809133483414833198756788775535881248246826300724309661153657369623936920700335257279241989433500185628456460063517255105263039563818932630292977574191454211120870096601177392010346480172917499224782953004715344586164807625856906052719172104608933697462483033093634938728089609739272342773593066073283324091902426388710813678603065632118768482557134141195559138895447025536063956384720807097622755038911702634363541447844018555725331993401193398200118907996613645502114590626926188763138672790783947659690938030086960880152161644852860961482091756003490074024710711903351284896100631055891788455269595953099794250712868215086577059995951166265002263292793224172186731196286347549208206172601982229476414892560198589192940562225705460307374434327732734820240660245118396821244745828139118293952145802357241963647774965331008601954352609421265031099485960366703405858234499423243474891571332781750481738747367698730938423446703466986453171501895013172316984140105986068770871594350346305444192216580712899359605948678220048960645500254912908224335483059293899807825185127924011440496551465056907541936583692312081452452494357561108078922497390526591542777337541991399783616063581879244704807543251464617342201079236329990824574570474740375039293670161313898076068880471111134888743278191116857090514265367149945761725673116294308172872311220090706944184218880565820138282914013811864453840533815823529817700496 (4*i)) 15 else 0

private def compactPrime (p : Nat) : Bool :=
  bif p.blt 100 then decide p.Prime
  else (Nat.gcd p 2305567963945518424753102147331756070).beq 1

private def rankOK (i p : Nat) : Bool :=
  let j := reverseDigits p
  (Nat.blt 0 j && j.blt 10000) && (heightAt i).beq (heightAt j + 1) && (heightAt i).ble 9 &&
    (i.beq 1 || (heightAt i).ble 8)

private def sweep (stop : Nat) : Nat → Nat → Nat → Bool
  | 0, _, i => i.beq stop
  | k+1, p, i =>
    bif compactPrime p then rankOK i p && sweep stop k (p+1) (i+1)
    else sweep stop k (p+1) i

private theorem compactPrimeSpec (p : Nat) (hb : p < 10000) :
    compactPrime p = true ↔ p.Prime := by
  unfold compactPrime
  simp only [Bool.cond_eq_ite, Nat.blt_eq]
  split
  · exact decide_eq_true_iff
  · rename_i ge
    have hn : 1 < p := by omega
    have hv : primorial 99 = 2305567963945518424753102147331756070 := by decide +kernel
    rw [← hv, Nat.beq_eq]
    constructor
    · intro cop
      by_contra bad
      have hq : Nat.Prime p.minFac := Nat.minFac_prime (by omega)
      have hs : p.minFac * p.minFac ≤ p := (Nat.le_div_iff_mul_le hq.pos).mp
        (Nat.minFac_le_div (by omega) bad)
      have bound : p.minFac ≤ 99 := by
        have h := Nat.le_sqrt.mpr hs
        have h' := Nat.sqrt_lt.mpr (show p < 100*100 by omega)
        omega
      have hg := Nat.dvd_gcd (Nat.minFac_dvd p) (hq.dvd_primorial_iff.mpr bound)
      rw [cop] at hg
      exact hq.ne_one (Nat.eq_one_of_dvd_one hg)
    · intro pr
      exact pr.coprime_iff_not_dvd.mpr fun h => ge (Nat.lt_succ_of_le (pr.dvd_primorial_iff.mp h))

private noncomputable def stepAt (i : Nat) : Nat :=
  reverseDigits (Nat.nth Nat.Prime (i-1))

private def rankStep (i : Nat) : Prop :=
  0 < stepAt i ∧ stepAt i < 10000 ∧ heightAt i = heightAt (stepAt i) + 1 ∧ heightAt i ≤ 9 ∧
    (i = 1 ∨ heightAt i ≤ 8)

private theorem rankSpec (p i : Nat) (hi : Nat.primeCounting' p + 1 = i)
    (hp : p.Prime) (hc : rankOK i p = true) : rankStep i := by
  have eq : stepAt i = reverseDigits p := by
    rw [stepAt, ← hi, Nat.add_sub_cancel]
    exact congrArg reverseDigits (Nat.nth_count hp)
  rw [rankStep, eq]
  simp only [rankOK, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.ble_eq] at hc
  exact ⟨hc.1.1.1.1, hc.1.1.1.2, hc.1.1.2, hc.1.2, hc.2⟩

private def sweepValid (a₀ b₀ i j : Nat) : Prop :=
  Nat.primeCounting' a₀ + 1 = i →
    Nat.primeCounting' b₀ + 1 = j ∧ ∀ x, i ≤ x → x < j → rankStep x

private theorem sweepSound {stop len p i : Nat} (hb : p+len ≤ 10000)
    (hc : sweep stop len p i = true) : sweepValid p (p+len) i stop := by
  induction len generalizing p i with
  | zero =>
    rw [sweep, Nat.beq_eq] at hc
    subst stop
    exact fun h => ⟨h, fun _ ha ht => False.elim (Nat.not_le_of_gt ht ha)⟩
  | succ k ih =>
    intro h
    rw [sweep] at hc
    rw [show p+k.succ = p+1+k by omega]
    cases hq : compactPrime p with
    | true =>
      rw [Bool.cond_pos hq, Bool.and_eq_true] at hc
      have pri := (compactPrimeSpec p (by omega)).mp hq
      have e : Nat.primeCounting' (p+1) + 1 = i+1 :=
        (congrArg (· + 1) (Nat.count_succ_eq_succ_count (p:=Nat.Prime) pri)).trans
          (congrArg (· + 1) h)
      obtain ⟨last,rest⟩ := ih (by omega : p+1+k ≤ 10000) hc.2 e
      refine ⟨last, fun x hx hb' => ?_⟩
      rcases Nat.eq_or_lt_of_le hx with hxi|hlt
      · rw [← hxi]
        exact rankSpec _ _ h pri hc.1
      · exact rest x hlt hb'
    | false =>
      rw [Bool.cond_neg hq] at hc
      have np : ¬ p.Prime := fun hp => by
        have t := (compactPrimeSpec p (by omega)).mpr hp
        rw [hq] at t
        contradiction
      have e : Nat.primeCounting' (p+1) + 1 = i :=
        (congrArg (· + 1) (Nat.count_succ_eq_count (p:=Nat.Prime) np)).trans h
      exact ih (by omega : p+1+k ≤ 10000) hc e

private theorem linkSweeps {p q r i j k : Nat} (u : sweepValid p q i j) (v : sweepValid q r j k) :
    sweepValid p r i k := by
  intro h
  obtain ⟨hq,a⟩ := u h
  obtain ⟨hr,b⟩ := v hq
  refine ⟨hr, fun x hx hy => ?_⟩
  rcases Nat.lt_or_ge x j with l|g
  · exact a x hx l
  · exact b x g hy

private theorem scan0 : sweep 47 200 0 1 = true := by decide +kernel

private theorem part0 : sweepValid 0 200 1 47 :=
  @sweepSound 47 200 0 1 (by decide) scan0

private theorem scan200 : sweep 79 200 200 47 = true := by decide +kernel

private theorem part200 : sweepValid 200 400 47 79 :=
  @sweepSound 79 200 200 47 (by decide) scan200

private theorem scan400 : sweep 110 200 400 79 = true := by decide +kernel

private theorem part400 : sweepValid 400 600 79 110 :=
  @sweepSound 110 200 400 79 (by decide) scan400

private theorem scan600 : sweep 140 200 600 110 = true := by decide +kernel

private theorem part600 : sweepValid 600 800 110 140 :=
  @sweepSound 140 200 600 110 (by decide) scan600

private theorem scan800 : sweep 169 200 800 140 = true := by decide +kernel

private theorem part800 : sweepValid 800 1000 140 169 :=
  @sweepSound 169 200 800 140 (by decide) scan800

private theorem scan1000 : sweep 197 200 1000 169 = true := by decide +kernel

private theorem part1000 : sweepValid 1000 1200 169 197 :=
  @sweepSound 197 200 1000 169 (by decide) scan1000

private theorem scan1200 : sweep 223 200 1200 197 = true := by decide +kernel

private theorem part1200 : sweepValid 1200 1400 197 223 :=
  @sweepSound 223 200 1200 197 (by decide) scan1200

private theorem scan1400 : sweep 252 200 1400 223 = true := by decide +kernel

private theorem part1400 : sweepValid 1400 1600 223 252 :=
  @sweepSound 252 200 1400 223 (by decide) scan1400

private theorem scan1600 : sweep 279 200 1600 252 = true := by decide +kernel

private theorem part1600 : sweepValid 1600 1800 252 279 :=
  @sweepSound 279 200 1600 252 (by decide) scan1600

private theorem scan1800 : sweep 304 200 1800 279 = true := by decide +kernel

private theorem part1800 : sweepValid 1800 2000 279 304 :=
  @sweepSound 304 200 1800 279 (by decide) scan1800

private theorem scan2000 : sweep 328 200 2000 304 = true := by decide +kernel

private theorem part2000 : sweepValid 2000 2200 304 328 :=
  @sweepSound 328 200 2000 304 (by decide) scan2000

private theorem scan2200 : sweep 358 200 2200 328 = true := by decide +kernel

private theorem part2200 : sweepValid 2200 2400 328 358 :=
  @sweepSound 358 200 2200 328 (by decide) scan2200

private theorem scan2400 : sweep 379 200 2400 358 = true := by decide +kernel

private theorem part2400 : sweepValid 2400 2600 358 379 :=
  @sweepSound 379 200 2400 358 (by decide) scan2400

private theorem scan2600 : sweep 408 200 2600 379 = true := by decide +kernel

private theorem part2600 : sweepValid 2600 2800 379 408 :=
  @sweepSound 408 200 2600 379 (by decide) scan2600

private theorem scan2800 : sweep 431 200 2800 408 = true := by decide +kernel

private theorem part2800 : sweepValid 2800 3000 408 431 :=
  @sweepSound 431 200 2800 408 (by decide) scan2800

private theorem scan3000 : sweep 453 200 3000 431 = true := by decide +kernel

private theorem part3000 : sweepValid 3000 3200 431 453 :=
  @sweepSound 453 200 3000 431 (by decide) scan3000

private theorem scan3200 : sweep 479 200 3200 453 = true := by decide +kernel

private theorem part3200 : sweepValid 3200 3400 453 479 :=
  @sweepSound 479 200 3200 453 (by decide) scan3200

private theorem scan3400 : sweep 504 200 3400 479 = true := by decide +kernel

private theorem part3400 : sweepValid 3400 3600 479 504 :=
  @sweepSound 504 200 3400 479 (by decide) scan3400

private theorem scan3600 : sweep 529 200 3600 504 = true := by decide +kernel

private theorem part3600 : sweepValid 3600 3800 504 529 :=
  @sweepSound 529 200 3600 504 (by decide) scan3600

private theorem scan3800 : sweep 551 200 3800 529 = true := by decide +kernel

private theorem part3800 : sweepValid 3800 4000 529 551 :=
  @sweepSound 551 200 3800 529 (by decide) scan3800

private theorem scan4000 : sweep 575 200 4000 551 = true := by decide +kernel

private theorem part4000 : sweepValid 4000 4200 551 575 :=
  @sweepSound 575 200 4000 551 (by decide) scan4000

private theorem scan4200 : sweep 600 200 4200 575 = true := by decide +kernel

private theorem part4200 : sweepValid 4200 4400 575 600 :=
  @sweepSound 600 200 4200 575 (by decide) scan4200

private theorem scan4400 : sweep 623 200 4400 600 = true := by decide +kernel

private theorem part4400 : sweepValid 4400 4600 600 623 :=
  @sweepSound 623 200 4400 600 (by decide) scan4400

private theorem scan4600 : sweep 647 200 4600 623 = true := by decide +kernel

private theorem part4600 : sweepValid 4600 4800 623 647 :=
  @sweepSound 647 200 4600 623 (by decide) scan4600

private theorem scan4800 : sweep 670 200 4800 647 = true := by decide +kernel

private theorem part4800 : sweepValid 4800 5000 647 670 :=
  @sweepSound 670 200 4800 647 (by decide) scan4800

private theorem scan5000 : sweep 693 200 5000 670 = true := by decide +kernel

private theorem part5000 : sweepValid 5000 5200 670 693 :=
  @sweepSound 693 200 5000 670 (by decide) scan5000

private theorem scan5200 : sweep 713 200 5200 693 = true := by decide +kernel

private theorem part5200 : sweepValid 5200 5400 693 713 :=
  @sweepSound 713 200 5200 693 (by decide) scan5200

private theorem scan5400 : sweep 739 200 5400 713 = true := by decide +kernel

private theorem part5400 : sweepValid 5400 5600 713 739 :=
  @sweepSound 739 200 5400 713 (by decide) scan5400

private theorem scan5600 : sweep 761 200 5600 739 = true := by decide +kernel

private theorem part5600 : sweepValid 5600 5800 739 761 :=
  @sweepSound 761 200 5600 739 (by decide) scan5600

private theorem scan5800 : sweep 784 200 5800 761 = true := by decide +kernel

private theorem part5800 : sweepValid 5800 6000 761 784 :=
  @sweepSound 784 200 5800 761 (by decide) scan5800

private theorem scan6000 : sweep 807 200 6000 784 = true := by decide +kernel

private theorem part6000 : sweepValid 6000 6200 784 807 :=
  @sweepSound 807 200 6000 784 (by decide) scan6000

private theorem scan6200 : sweep 835 200 6200 807 = true := by decide +kernel

private theorem part6200 : sweepValid 6200 6400 807 835 :=
  @sweepSound 835 200 6200 807 (by decide) scan6200

private theorem scan6400 : sweep 854 200 6400 835 = true := by decide +kernel

private theorem part6400 : sweepValid 6400 6600 835 854 :=
  @sweepSound 854 200 6400 835 (by decide) scan6400

private theorem scan6600 : sweep 876 200 6600 854 = true := by decide +kernel

private theorem part6600 : sweepValid 6600 6800 854 876 :=
  @sweepSound 876 200 6600 854 (by decide) scan6600

private theorem scan6800 : sweep 901 200 6800 876 = true := by decide +kernel

private theorem part6800 : sweepValid 6800 7000 876 901 :=
  @sweepSound 901 200 6800 876 (by decide) scan6800

private theorem scan7000 : sweep 920 200 7000 901 = true := by decide +kernel

private theorem part7000 : sweepValid 7000 7200 901 920 :=
  @sweepSound 920 200 7000 901 (by decide) scan7000

private theorem scan7200 : sweep 940 200 7200 920 = true := by decide +kernel

private theorem part7200 : sweepValid 7200 7400 920 940 :=
  @sweepSound 940 200 7200 920 (by decide) scan7200

private theorem scan7400 : sweep 966 200 7400 940 = true := by decide +kernel

private theorem part7400 : sweepValid 7400 7600 940 966 :=
  @sweepSound 966 200 7400 940 (by decide) scan7400

private theorem scan7600 : sweep 988 200 7600 966 = true := by decide +kernel

private theorem part7600 : sweepValid 7600 7800 966 988 :=
  @sweepSound 988 200 7600 966 (by decide) scan7600

private theorem scan7800 : sweep 1008 200 7800 988 = true := by decide +kernel

private theorem part7800 : sweepValid 7800 8000 988 1008 :=
  @sweepSound 1008 200 7800 988 (by decide) scan7800

private theorem scan8000 : sweep 1029 200 8000 1008 = true := by decide +kernel

private theorem part8000 : sweepValid 8000 8200 1008 1029 :=
  @sweepSound 1029 200 8000 1008 (by decide) scan8000

private theorem scan8200 : sweep 1052 200 8200 1029 = true := by decide +kernel

private theorem part8200 : sweepValid 8200 8400 1029 1052 :=
  @sweepSound 1052 200 8200 1029 (by decide) scan8200

private theorem scan8400 : sweep 1072 200 8400 1052 = true := by decide +kernel

private theorem part8400 : sweepValid 8400 8600 1052 1072 :=
  @sweepSound 1072 200 8400 1052 (by decide) scan8400

private theorem scan8600 : sweep 1096 200 8600 1072 = true := by decide +kernel

private theorem part8600 : sweepValid 8600 8800 1072 1096 :=
  @sweepSound 1096 200 8600 1072 (by decide) scan8600

private theorem scan8800 : sweep 1118 200 8800 1096 = true := by decide +kernel

private theorem part8800 : sweepValid 8800 9000 1096 1118 :=
  @sweepSound 1118 200 8800 1096 (by decide) scan8800

private theorem scan9000 : sweep 1141 200 9000 1118 = true := by decide +kernel

private theorem part9000 : sweepValid 9000 9200 1118 1141 :=
  @sweepSound 1141 200 9000 1118 (by decide) scan9000

private theorem scan9200 : sweep 1163 200 9200 1141 = true := by decide +kernel

private theorem part9200 : sweepValid 9200 9400 1141 1163 :=
  @sweepSound 1163 200 9200 1141 (by decide) scan9200

private theorem scan9400 : sweep 1185 200 9400 1163 = true := by decide +kernel

private theorem part9400 : sweepValid 9400 9600 1163 1185 :=
  @sweepSound 1185 200 9400 1163 (by decide) scan9400

private theorem scan9600 : sweep 1209 200 9600 1185 = true := by decide +kernel

private theorem part9600 : sweepValid 9600 9800 1185 1209 :=
  @sweepSound 1209 200 9600 1185 (by decide) scan9600

private theorem scan9800 : sweep 1230 200 9800 1209 = true := by decide +kernel

private theorem part9800 : sweepValid 9800 10000 1209 1230 :=
  @sweepSound 1230 200 9800 1209 (by decide) scan9800

private theorem wholeSweep : sweepValid 0 10000 1 1230 :=
  (linkSweeps (linkSweeps (linkSweeps (linkSweeps (linkSweeps part0
    (linkSweeps part200
    part400))
    (linkSweeps part600
    (linkSweeps part800
    part1000)))
    (linkSweeps (linkSweeps part1200
    (linkSweeps part1400
    part1600))
    (linkSweeps part1800
    (linkSweeps part2000
    part2200))))
    (linkSweeps (linkSweeps (linkSweeps part2400
    (linkSweeps part2600
    part2800))
    (linkSweeps part3000
    (linkSweeps part3200
    part3400)))
    (linkSweeps (linkSweeps part3600
    (linkSweeps part3800
    part4000))
    (linkSweeps (linkSweeps part4200
    part4400)
    (linkSweeps part4600
    part4800)))))
    (linkSweeps (linkSweeps (linkSweeps (linkSweeps part5000
    (linkSweeps part5200
    part5400))
    (linkSweeps part5600
    (linkSweeps part5800
    part6000)))
    (linkSweeps (linkSweeps part6200
    (linkSweeps part6400
    part6600))
    (linkSweeps part6800
    (linkSweeps part7000
    part7200))))
    (linkSweeps (linkSweeps (linkSweeps part7400
    (linkSweeps part7600
    part7800))
    (linkSweeps part8000
    (linkSweeps part8200
    part8400)))
    (linkSweeps (linkSweeps part8600
    (linkSweeps part8800
    part9000))
    (linkSweeps (linkSweeps part9200
    part9400)
    (linkSweeps part9600
    part9800))))))

private theorem reverseLarge (p e : Nat) (hp : Nat.Prime p) (h : 10^e ≤ p) :
    10^e ≤ reverseDigits p := by
  have hn : 0 < p % 10 := by
    by_contra! bad
    have dvd : 10 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    rcases (Nat.dvd_prime hp).mp dvd with one|full
    · omega
    · have : Nat.Prime 10 := full.symm ▸ hp
      exact (by decide : ¬Nat.Prime 10) this
  have he : e < (Nat.digits 10 p).length := by
    by_contra! bad
    have a := Nat.pow_le_pow_right (by decide : 0 < 10) bad
    exact (Nat.lt_base_pow_length_digits (by decide : 1 < 10)).not_ge (a.trans h)
  rw [reverseDigits, Nat.digits_def' (by decide : 1 < 10) hp.pos, List.reverse_cons,
    Nat.ofDigits_append, List.length_reverse, Nat.ofDigits_cons, Nat.ofDigits_nil,
    Nat.mul_zero, Nat.add_zero]
  rw [Nat.digits_def' (by decide : 1 < 10) hp.pos, List.length_cons] at he
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ he))
    (Nat.le_trans (Nat.le_mul_of_pos_right _ hn) (Nat.le_add_left _ _))

private theorem prime_index (i : Nat) (hi : 0 < i) :
    Nat.primeCounting (Nat.nth Nat.Prime (i-1)) = i := by
  rw [Nat.primeCounting_eq_primeCounting'_succ]
  change Nat.count Nat.Prime (Nat.nth Nat.Prime (i-1) + 1) = i
  rw [Nat.count_succ_eq_succ_count (Nat.prime_nth_prime _)]
  change Nat.primeCounting' (Nat.nth Nat.Prime (i-1)) + 1 = i
  rw [Nat.primeCounting'_nth_eq]
  omega

private theorem largeStep (i : Nat) (hi : 1230 ≤ i)
    (h4 : Nat.primeCounting' 10000 + 1 = 1230) : 10000 ≤ stepAt i := by
  let p := Nat.nth Nat.Prime (i-1)
  have h : 10000 ≤ p := by
    by_contra! bad
    have hc := Nat.monotone_primeCounting' (show p+1 ≤ 10000 by omega)
    have e : Nat.primeCounting' (p+1) = i := prime_index i (by omega)
    omega
  exact reverseLarge p 4 (Nat.prime_nth_prime _) h

private theorem entersLarge (x : Nat) (hx : 0 < x)
    (h4 : Nat.primeCounting' 10000 + 1 = 1230)
    (hs : ∀ y, 1 ≤ y → y < 1230 → rankStep y) (n : Nat) (hr : heightAt x ≤ n) :
    1230 ≤ aStartAt x n := by
  have aux (k : Nat) :
      0 < aStartAt x k ∧ (1230 ≤ aStartAt x k ∨ heightAt (aStartAt x k) + k ≤ heightAt x) := by
    induction k with
    | zero => exact ⟨hx,.inr le_rfl⟩
    | succ k ih =>
      have step : aStartAt x (k+1) = stepAt (aStartAt x k) := by
        rw [aStartAt]
        exact if_neg ih.1.ne'
      rw [step]
      by_cases hl : 1230 ≤ aStartAt x k
      · have h := largeStep _ hl h4
        exact ⟨by omega,.inl (by omega)⟩
      · obtain ⟨pos,_,eq,_,_⟩ := hs _ ih.1 (by omega)
        have le := ih.2.resolve_left hl
        exact ⟨pos,.inr (by omega)⟩
  obtain ⟨pos,h|h⟩ := aux n
  · exact h
  by_contra! bad
  obtain ⟨_,_,eq,_,_⟩ := hs _ pos bad
  omega

private theorem earlySmall (x n : Nat) (hx : 1 ≤ x) (hx' : x < 10000)
    (hs : ∀ y, 1 ≤ y → y < 1230 → rankStep y) (hn : n ≤ heightAt x) :
    aStartAt x n < 10000 := by
  have aux (k : Nat) (hk : k ≤ heightAt x) :
      0 < aStartAt x k ∧ aStartAt x k < 10000 ∧ heightAt (aStartAt x k) + k = heightAt x := by
    induction k with
    | zero => exact ⟨hx,hx',rfl⟩
    | succ k ih =>
      obtain ⟨pos,_,hh⟩ := ih (by omega)
      have hl : aStartAt x k < 1230 := by
        by_contra! bad
        have hf : (aStartAt x k).blt 1230 = false :=
          (Bool.not_eq_true _).mp fun h => bad.not_gt (Nat.blt_eq.mp h)
        rw [heightAt, Bool.cond_neg hf] at hh
        omega
      obtain ⟨h1,h2,eq,_,_⟩ := hs _ pos hl
      have step : aStartAt x (k+1) = stepAt (aStartAt x k) := by
        rw [aStartAt]
        exact if_neg pos.ne'
      rw [step]
      exact ⟨h1,h2,by omega⟩
  exact (aux n hn).2.1

private theorem sharpIndex
    (bound : ∀ k : Nat, Nat.primeCounting (10^(k+5)) < 10^(k+4))
    (s : sweepValid 0 10000 1 1230)
    (n : Nat) :
    (∀ x : Nat, 1 < x → ∀ k : Nat, 10^(k+4) ≤ aStartAt x (n+k)) ↔ 9 ≤ n := by
  obtain ⟨h4,hs⟩ := s rfl
  constructor
  · intro h
    by_contra! bad
    have r : heightAt 2 = 8 := by decide +kernel
    have f := earlySmall 2 n (by decide) (by decide) hs (by omega)
    exact f.not_ge (h 2 (by decide) 0)
  · intro hn x hx k
    induction k with
    | zero =>
      have h9 : heightAt x ≤ 8 := by
        rcases Nat.lt_or_ge x 1230 with hl|hl
        · obtain ⟨_,_,_,_,h⟩ := hs x (by omega) hl
          omega
        · have hf : x.blt 1230 = false := (Bool.not_eq_true _).mp fun h => hl.not_gt (Nat.blt_eq.mp h)
          rw [heightAt, Bool.cond_neg hf]
          omega
      have he := entersLarge x (by omega) h4 hs (n-1) (by omega)
      have step : aStartAt x (n+0) = stepAt (aStartAt x (n-1)) := by
        rw [show n+0=n-1+1 by omega,aStartAt]
        exact if_neg (by omega : aStartAt x (n-1) ≠ 0)
      rw [step]
      exact largeStep _ he h4
    | succ k ih =>
      let y := aStartAt x (n+k)
      have hy : 0 < y := Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) ih
      have step : aStartAt x (n+k.succ) = stepAt y := by
        rw [show n+k.succ=n+k+1 by omega, aStartAt]
        exact if_neg hy.ne'
      let p := Nat.nth Nat.Prime (y-1)
      have big : 10^(k+5) ≤ p := by
        by_contra! bad
        have upper := (Nat.monotone_primeCounting bad.le).trans_lt (bound k)
        have e : Nat.primeCounting p = y := prime_index y hy
        exact (upper.trans_le ih).ne e
      rw [step]
      exact reverseLarge p (k+5) (Nat.prime_nth_prime _) big

theorem Opn.decimalDelay :
    ∀ n : ℕ, (∀ x : ℕ, 1 < x → ∀ k : ℕ, 10^(k+4) ≤ aStartAt x (n+k)) ↔ 9 ≤ n := by
  exact sharpIndex (countFromThreeDecades wheel5 wheel6 wheel7) wholeSweep
