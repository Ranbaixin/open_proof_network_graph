import Mathlib
import Defs.Local
import Nodes.«variant-32f55eb6».Context

open OeisA260194

-- Ranbaixin, with OpenAI Codex (GPT-6). The modular abstraction is
-- inspired by Chhines, https://github.com/chhines/oeis-a260194-proof .
-- The cover and its two finite-window potentials were generated afresh.
-- A box contains the last two jumps, two potential values, restrictions
-- (modulus, allowed bit mask), and instructions indexed by the next jump.
private abbrev Pairs := List (Nat × Nat)
private abbrev JumpBox := Nat × Nat × Nat × Nat × Pairs × Pairs

private def oldJump (b : JumpBox) := b.1
private def lastJump (b : JumpBox) := b.2.1
private def lowCost (b : JumpBox) := b.2.2.1
private def highCost (b : JumpBox) := b.2.2.2.1
private def filters (b : JumpBox) := b.2.2.2.2.1
private def linksOut (b : JumpBox) := b.2.2.2.2.2

private def canUse (q r : Nat) : Pairs → Bool
  | [] => true
  | p :: ps => bif p.1.beq q then p.2.testBit r else canUse q r ps

private def route (d : Nat) : Pairs → Nat
  | [] => 0
  | p :: ps => bif p.1.beq d then p.2 else route d ps

-- If d = gcd(v,s) and r = v mod q, their projections modulo gcd(q,s)
-- have the same gcd with that modulus. Hence all possible successor
-- residues can be checked without enumerating the full period.
private def propagates (ms : Pairs) (s d q mask : Nat) : Bool :=
  let g := Nat.gcd q s
  Nat.blt 0 q && (List.range q).all fun r =>
    !(canUse q r ms && (Nat.gcd r g).beq (Nat.gcd d g)) ||
      mask.testBit ((r + d) % q)

private def instruction (boxes : Nat → JumpBox) (count : Nat) (b : JumpBox)
    (d code : Nat) : Bool :=
  bif code.blt 32 then propagates (filters b) (oldJump b + lastJump b) d code 0
  else
    let next := boxes (code - 32)
    (code - 32).blt count && (oldJump next).beq (lastJump b) && (lastJump next).beq d &&
    d.ble 74 && !(d.beq 14) &&
    (lowCost next + 21).ble (lowCost b + 10*d) &&
    (highCost next + 10*d).ble (highCost b + 44) &&
    (filters next).all fun m =>
      propagates (filters b) (oldJump b + lastJump b) d m.1 m.2

private def rowClosed (boxes : Nat → JumpBox) (count i : Nat) : Bool :=
  let b := boxes i
  let s := oldJump b + lastJump b
  Nat.blt 0 s && (lowCost b).ble 117 && (highCost b).ble 3104 &&
    (List.range s).all fun k =>
      !((s % (k+1)).beq 0) ||
        instruction boxes count b (k+1) (route (k+1) (linksOut b))

private def runRows (boxes : Nat → JumpBox) (count start len : Nat) : Bool :=
  (List.range len).all fun k => rowClosed boxes count (start + k)

private def fits (ms : Pairs) (v : Nat) : Prop :=
  ∀ m ∈ ms, m.2.testBit (v % m.1) = true

private theorem coverResidue (ms : Pairs) (v q : Nat) (h : fits ms v) :
    canUse q (v % q) ms = true := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    unfold canUse
    by_cases e : m.1 = q
    · subst q
      rw [Bool.cond_pos (Nat.beq_eq.mpr rfl)]
      exact h m (by simp)
    · have f : m.1.beq q = false := (Bool.not_eq_true _).mp (fun hq => e (Nat.beq_eq.mp hq))
      rw [Bool.cond_neg f]
      exact ih fun z hz => h z (List.mem_cons.mpr (.inr hz))

private theorem gcdProjection (v s q : Nat) :
    Nat.gcd (v % q) (Nat.gcd q s) =
      Nat.gcd (Nat.gcd v s) (Nat.gcd q s) := by
  let g := Nat.gcd q s
  have hq : g ∣ q := Nat.gcd_dvd_left q s
  have hs : g ∣ s := Nat.gcd_dvd_right q s
  calc
    Nat.gcd (v % q) g = Nat.gcd g (v % q) := Nat.gcd_comm _ _
    _ = Nat.gcd (v % q % g) g := Nat.gcd_rec _ _
    _ = Nat.gcd (v % g) g := by rw [Nat.mod_mod_of_dvd v hq]
    _ = Nat.gcd g v := (Nat.gcd_rec _ _).symm
    _ = Nat.gcd v g := Nat.gcd_comm _ _
    _ = Nat.gcd (Nat.gcd v s) g := by rw [Nat.gcd_assoc, Nat.gcd_eq_right hs]

private theorem propagateSound (ms : Pairs) (v s d q mask : Nat) (h : fits ms v)
    (hd : d = Nat.gcd v s) (hp : propagates ms s d q mask = true) :
    mask.testBit ((v+d) % q) = true := by
  subst d
  simp only [propagates, Bool.and_eq_true, Nat.blt_eq, List.all_eq_true] at hp
  have ok := hp.2 (v%q) (List.mem_range.mpr (Nat.mod_lt v hp.1))
  simpa only [coverResidue ms v q h, gcdProjection v s q, Nat.beq_refl, Bool.and_self,
    Bool.not_true, Bool.false_or, Nat.mod_add_mod] using ok

private def validMove (boxes : Nat → JumpBox) (count : Nat) (b : JumpBox)
    (v d : Nat) : Prop :=
  ∃ j < count, oldJump (boxes j) = lastJump b ∧ lastJump (boxes j) = d ∧
    d ≤ 74 ∧ d ≠ 14 ∧ lowCost (boxes j) + 21 ≤ lowCost b + 10*d ∧
    highCost (boxes j) + 10*d ≤ highCost b + 44 ∧ fits (filters (boxes j)) (v+d)

private theorem instructionSound (boxes : Nat → JumpBox) (count : Nat) (b : JumpBox)
    (v d code : Nat) (hf : fits (filters b) v) (hd : d = Nat.gcd v (oldJump b + lastJump b))
    (hc : instruction boxes count b d code = true) : validMove boxes count b v d := by
  unfold instruction at hc
  cases e : code.blt 32 with
  | true =>
    rw [Bool.cond_pos e] at hc
    have ff := propagateSound _ _ _ _ _ _ hf hd hc
    rw [Nat.zero_testBit] at ff
    contradiction
  | false =>
    rw [Bool.cond_neg e] at hc
    simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, Nat.beq_eq, Bool.not_eq_true',
      List.all_eq_true] at hc
    obtain ⟨⟨⟨⟨⟨⟨⟨j,x⟩,y⟩,cap⟩,avoid⟩,lo⟩,hi⟩,checks⟩ := hc
    refine ⟨code - 32, j, x, y, cap, ?_, lo, hi, ?_⟩
    · intro e
      subst d
      rw [e] at avoid
      contradiction
    · exact fun m hm => propagateSound _ _ _ _ _ _ hf hd (checks m hm)

private theorem rowSound (boxes : Nat → JumpBox) (count i v : Nat)
    (hf : fits (filters (boxes i)) v) (hc : rowClosed boxes count i = true) :
    lowCost (boxes i) ≤ 117 ∧ highCost (boxes i) ≤ 3104 ∧
    validMove boxes count (boxes i) v (Nat.gcd v (oldJump (boxes i) + lastJump (boxes i))) := by
  let s := oldJump (boxes i) + lastJump (boxes i)
  let d := Nat.gcd v s
  simp only [rowClosed, Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq, List.all_eq_true] at hc
  obtain ⟨⟨⟨pos,lo⟩,hi⟩,checks⟩ := hc
  have hp : 0 < d := Nat.gcd_pos_of_pos_right v pos
  have hd : d ∣ s := Nat.gcd_dvd_right v s
  have hle : d ≤ s := Nat.le_of_dvd pos hd
  have check := checks (d-1) (List.mem_range.mpr (show d-1 < s by omega))
  rw [show d-1+1=d by omega, Nat.mod_eq_zero_of_dvd hd, Nat.beq_refl, Bool.not_true,
    Bool.false_or] at check
  exact ⟨lo,hi,instructionSound _ _ _ _ _ _ hf rfl check⟩

private theorem chunkSound (boxes : Nat → JumpBox) (count start len i : Nat)
    (hc : runRows boxes count start len = true) (ha : start ≤ i) (hb : i < start+len) :
    rowClosed boxes count i = true := by
  have h := List.all_eq_true.mp hc (i-start) (List.mem_range.mpr (by omega))
  rwa [Nat.add_sub_of_le ha] at h

-- For a box at time n+3 the two stored differences telescope exactly.
private def occupies (b : JumpBox) (n : Nat) : Prop :=
  a (n+2) = a (n+1) + oldJump b ∧ a (n+3) = a (n+2) + lastJump b ∧
    fits (filters b) (a (n+3))

private def coversAll (boxes : Nat → JumpBox) (count : Nat) : Prop :=
  ∀ i < count, rowClosed boxes count i = true

private theorem recurrenceGcd (u x y v : Nat) (h : v = u+x+y) :
    Nat.gcd v u = Nat.gcd v (x+y) := by
  rw [h, Nat.add_assoc, Nat.gcd_self_add_left, Nat.gcd_add_self_left, Nat.gcd_comm]

private theorem nextOccupied (boxes : Nat → JumpBox) (count n i : Nat)
    (hc : coversAll boxes count) (hi : i < count) (ho : occupies (boxes i) n) :
    ∃ j < count, occupies (boxes j) (n+1) ∧
      a (n+4) ≤ a (n+3)+74 ∧ a (n+4) ≠ a (n+3)+14 ∧
      10*a (n+3) + 21 + lowCost (boxes j) ≤ 10*a (n+4) + lowCost (boxes i) ∧
      10*a (n+4) + highCost (boxes j) ≤ 10*a (n+3) + 44 + highCost (boxes i) := by
  let b := boxes i
  let d := Nat.gcd (a (n+3)) (oldJump b + lastJump b)
  have he : a (n+3) = a (n+1) + oldJump b + lastJump b := by rw [ho.2.1, ho.1]
  have hn : a (n+4) = a (n+3) + d := by
    have hrec : a (n+4) = a (n+3) + Nat.gcd (a (n+3)) (a (n+1)) := by
      change a (n+1+3) = a (n+1+2) + Nat.gcd (a (n+1+2)) (a (n+1))
      rw [a]
    exact hrec.trans (congrArg (a (n+3) + ·) (recurrenceGcd _ _ _ _ he))
  obtain ⟨_,_,j,hj,hx,hy,cap,avoid,lo,hi',fit⟩ :=
    rowSound boxes count i _ ho.2.2 (hc i hi)
  refine ⟨j,hj,⟨?_,?_,?_⟩,?_,?_,?_,?_⟩
  · rw [hx]; exact ho.2.1
  · rw [hy]; exact hn
  · change fits _ (a (n+4))
    rw [hn]; exact fit
  · rw [hn]; exact Nat.add_le_add_left cap _
  · exact fun bad => avoid (Nat.add_left_cancel (hn.symm.trans bad))
  · change lowCost (boxes j) + 21 ≤ lowCost (boxes i) + 10*d at lo
    omega
  · change highCost (boxes j) + 10*d ≤ highCost (boxes i) + 44 at hi'
    omega

private theorem timeOccupied (boxes : Nat → JumpBox) (count : Nat)
    (hc : coversAll boxes count) (hp : 0 < count) (ht : occupies (boxes 0) 0)
    (n : Nat) : ∃ i < count, occupies (boxes i) n := by
  induction n with
  | zero => exact ⟨0,hp,ht⟩
  | succ n ih =>
    obtain ⟨i,hi,ho⟩ := ih
    obtain ⟨j,hj,hj',_⟩ := nextOccupied _ _ _ _ hc hi ho
    exact ⟨j,hj,hj'⟩

-- The second potential on the right and the first on the left ensure
-- cancellation through any finite chain. No cycle search is trusted.
private theorem pathBound (boxes : Nat → JumpBox) (count : Nat) (hc : coversAll boxes count)
    (n k i : Nat) (hi : i < count) (ho : occupies (boxes i) n) :
    10*a (n+3) + 21*k ≤ 10*a (n+3+k) + lowCost (boxes i) ∧
    10*a (n+3+k) ≤ 10*a (n+3) + 44*k + highCost (boxes i) := by
  induction k generalizing n i with
  | zero => simp
  | succ k ih =>
    obtain ⟨j,hj,hj',_,_,lo,up⟩ := nextOccupied _ _ _ _ hc hi ho
    obtain ⟨lo',up'⟩ := ih (n+1) j hj hj'
    rw [show n+3+k.succ = n+1+3+k by omega]
    rw [show n+4=n+1+3 by omega] at lo up
    constructor <;> omega

private theorem affineBounds (boxes : Nat → JumpBox) (count : Nat) (hc : coversAll boxes count)
    (hp : 0 < count) (ht : occupies (boxes 0) 0) (startup : lowCost (boxes 0) ≤ 64)
    (m k : Nat) :
    10*a m + 21*k ≤ 10*a (m+k) + 117 ∧ 10*a (m+k) ≤ 10*a m + 44*k + 3104 := by
  by_cases late : 3 ≤ m
  · obtain ⟨n, rfl⟩ : ∃ n, m = n+3 := ⟨m-3,by omega⟩
    obtain ⟨i,hi,h⟩ := timeOccupied _ _ hc hp ht n
    obtain ⟨lo,up⟩ := pathBound _ _ hc n k i hi h
    obtain ⟨s,t,_⟩ := rowSound _ _ _ _ h.2.2 (hc i hi)
    constructor <;> omega
  · have init (i : Nat) (h : i < 3) : a i = 1 := by
      have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases this with rfl | rfl | rfl <;> decide
    have h1 := init m (by omega)
    by_cases full : 3 ≤ m+k
    · obtain ⟨lo,up⟩ := pathBound _ _ hc 0 (m+k-3) 0 hp ht
      obtain ⟨_,t,_⟩ := rowSound _ _ _ _ ht.2.2 (hc 0 hp)
      rw [show 0+3+(m+k-3) = m+k by omega] at lo up
      have h3 : a (0+3) = 2 := by decide
      constructor <;> omega
    · have h2 := init (m+k) (by omega)
      constructor <;> omega

private theorem shortJumps (boxes : Nat → JumpBox) (count : Nat) (hc : coversAll boxes count)
    (hp : 0 < count) (ht : occupies (boxes 0) 0) (m : Nat) :
    a (m+1) ≤ a m + 74 ∧ a (m+1) ≠ a m + 14 := by
  by_cases late : 3 ≤ m
  · obtain ⟨n, rfl⟩ : ∃ n, m = n+3 := ⟨m-3,by omega⟩
    obtain ⟨i,hi,h⟩ := timeOccupied _ _ hc hp ht n
    obtain ⟨_,_,_,cap,avoid,_⟩ := nextOccupied _ _ _ _ hc hi h
    exact ⟨cap,avoid⟩
  · have : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide

private def table0 (i : Nat) : JumpBox :=
  bif i.blt 8 then
    bif i.blt 4 then
      bif i.blt 2 then
        bif i.blt 1 then
          (0,1,41,1210,[(5,4),(7,4),(8,38),(9,4)],[(1,33)])
        else
          (1,1,30,1244,[(5,8),(7,8),(8,76),(9,8)],[(1,34),(2,35)])
      else
        bif i.blt 3 then
          (1,1,4,0,[(5,16),(7,16),(8,16),(9,16)],[(1,8),(2,36)])
        else
          (1,2,29,1268,[(5,1),(7,32),(8,17),(9,32)],[(1,37),(3,9)])
    else
      bif i.blt 6 then
        bif i.blt 5 then
          (1,2,3,0,[(5,2),(7,64),(8,64),(9,64)],[(1,9),(3,38)])
        else
          (2,1,18,1302,[(5,2),(7,64),(8,34),(9,64)],[(1,9),(3,39)])
      else
        bif i.blt 7 then
          (2,3,12,0,[(5,16),(7,4),(8,2),(9,1)],[(1,40),(5,5)])
        else
          (1,3,27,1316,[(5,16),(7,4),(8,17),(9,1)],[(1,8),(2,8),(4,41)])
  else
    bif i.blt 12 then
      bif i.blt 10 then
        bif i.blt 9 then
          (3,1,1,0,[(5,1),(7,8),(8,4),(9,2)],[(1,8),(2,42),(4,8)])
        else
          (3,4,46,1320,[(5,8),(7,64),(8,17),(9,16)],[(1,43),(7,7)])
      else
        bif i.blt 11 then
          (1,2,0,0,[(5,4),(7,32),(8,16),(9,8)],[(1,9),(3,44)])
        else
          (4,1,35,1354,[(5,16),(7,1),(8,34),(9,32)],[(1,45),(5,5)])
    else
      bif i.blt 14 then
        bif i.blt 13 then
          (2,3,0,6,[(5,1),(7,2),(8,128),(9,64)],[(1,5),(5,46)])
        else
          (1,1,24,1388,[(5,1),(7,2),(8,68),(9,64)],[(1,8),(2,47)])
      else
        bif i.blt 15 then
          (3,5,14,0,[(5,1),(7,64),(8,16),(9,4)],[(1,8),(2,8),(4,48),(8,8)])
        else
          (1,2,23,1412,[(5,4),(7,8),(8,17),(9,256)],[(1,49),(3,9)])

private def table16 (i : Nat) : JumpBox :=
  bif i.blt 24 then
    bif i.blt 20 then
      bif i.blt 18 then
        bif i.blt 17 then
          (5,4,33,0,[(5,16),(7,8),(8,17),(9,64)],[(1,9),(3,50),(9,9)])
        else
          (2,1,12,1446,[(5,8),(7,16),(8,34),(9,1)],[(1,9),(3,51)])
      else
        bif i.blt 19 then
          (4,3,42,0,[(5,4),(7,64),(8,136),(9,1)],[(1,52),(7,7)])
        else
          (1,3,21,1460,[(5,2),(7,1),(8,17),(9,8)],[(1,8),(2,8),(4,53)])
    else
      bif i.blt 22 then
        bif i.blt 21 then
          (3,1,31,0,[(5,8),(7,1),(8,17),(9,2)],[(1,8),(2,8),(4,54)])
        else
          (3,4,40,1464,[(5,1),(7,16),(8,17),(9,128)],[(1,55),(7,7)])
      else
        bif i.blt 23 then
          (1,4,50,0,[(5,4),(7,16),(8,17),(9,32)],[(1,56),(5,5)])
        else
          (4,1,29,1498,[(5,2),(7,32),(8,34),(9,256)],[(1,57),(5,5)])
  else
    bif i.blt 28 then
      bif i.blt 26 then
        bif i.blt 25 then
          (4,1,39,0,[(5,8),(7,32),(8,34),(9,64)],[(1,58),(5,5)])
        else
          (1,1,18,1532,[(5,4),(7,64),(8,68),(9,1)],[(1,8),(2,59)])
      else
        bif i.blt 27 then
          (1,1,28,0,[(5,16),(7,64),(8,68),(9,128)],[(1,8),(2,60)])
        else
          (1,2,17,1556,[(5,16),(7,2),(8,17),(9,4)],[(1,61),(3,9)])
    else
      bif i.blt 30 then
        bif i.blt 29 then
          (1,2,27,0,[(5,2),(7,2),(8,17),(9,1)],[(1,9),(3,62)])
        else
          (2,1,6,1590,[(5,1),(7,4),(8,34),(9,8)],[(1,9),(3,63)])
      else
        bif i.blt 31 then
          (2,3,36,0,[(5,16),(7,16),(8,136),(9,8)],[(1,64),(5,5)])
        else
          (1,3,15,1604,[(5,8),(7,32),(8,17),(9,64)],[(1,8),(2,8),(4,65)])

private def table32 (i : Nat) : JumpBox :=
  bif i.blt 40 then
    bif i.blt 36 then
      bif i.blt 34 then
        bif i.blt 33 then
          (3,1,25,0,[(5,1),(7,32),(8,17),(9,16)],[(1,8),(2,8),(4,66)])
        else
          (3,4,34,1608,[(5,4),(7,4),(8,17),(9,2)],[(1,67),(7,7)])
      else
        bif i.blt 35 then
          (1,4,44,0,[(5,16),(7,4),(8,17),(9,256)],[(1,68),(5,5)])
        else
          (4,1,23,1642,[(5,8),(7,8),(8,34),(9,4)],[(1,69),(5,5)])
    else
      bif i.blt 38 then
        bif i.blt 37 then
          (4,1,33,6,[(5,1),(7,8),(8,34),(9,1)],[(1,5),(5,70)])
        else
          (1,1,12,1676,[(5,16),(7,16),(8,68),(9,8)],[(1,8),(2,71)])
      else
        bif i.blt 39 then
          (1,5,62,0,[(5,1),(7,2),(8,68),(9,32)],[(1,8),(2,72),(3,8),(6,9)])
        else
          (1,2,11,1700,[(5,2),(7,64),(8,17),(9,32)],[(1,73),(3,9)])
  else
    bif i.blt 44 then
      bif i.blt 42 then
        bif i.blt 41 then
          (5,2,61,0,[(5,4),(7,8),(8,17),(9,128)],[(1,74),(7,7)])
        else
          (2,1,0,1734,[(5,4),(7,1),(8,34),(9,64)],[(1,9),(3,75)])
      else
        bif i.blt 43 then
          (2,1,50,0,[(5,8),(7,16),(8,34),(9,256)],[(1,76),(3,9)])
        else
          (1,3,0,1748,[(5,1),(7,8),(8,17),(9,1)],[(1,8),(2,8),(4,77)])
    else
      bif i.blt 46 then
        bif i.blt 45 then
          (1,1,39,0,[(5,16),(7,32),(8,68),(9,1)],[(1,8),(2,78)])
        else
          (3,4,7,1752,[(5,16),(7,1),(8,17),(9,16)],[(1,7),(7,79)])
      else
        bif i.blt 47 then
          (1,2,38,0,[(5,2),(7,1),(8,17),(9,4)],[(1,80),(3,9)])
        else
          (4,7,56,1726,[(5,2),(7,1),(8,136),(9,4)],[(1,81),(11,82)])

private def table48 (i : Nat) : JumpBox :=
  bif i.blt 56 then
    bif i.blt 52 then
      bif i.blt 50 then
        bif i.blt 49 then
          (2,1,27,0,[(5,4),(7,2),(8,34),(9,8)],[(1,9),(3,83)])
        else
          (7,1,45,1496,[(5,4),(7,2),(8,17),(9,8)],[(1,8),(2,8),(4,84),(8,85)])
      else
        bif i.blt 51 then
          (7,11,82,1660,[(5,4),(7,16),(8,68),(9,16)],[(1,8),(2,86),(3,8),(6,9),(9,8),(18,9)])
        else
          (1,3,36,0,[(5,1),(7,16),(8,17),(9,64)],[(1,8),(2,8),(4,87)])
    else
      bif i.blt 54 then
        bif i.blt 53 then
          (1,4,64,1368,[(5,2),(7,32),(8,17),(9,128)],[(1,88),(5,5)])
        else
          (1,8,41,1460,[(5,1),(7,4),(8,17),(9,4)],[(1,89),(3,9),(9,9)])
      else
        bif i.blt 55 then
          (11,2,81,1684,[(5,16),(7,64),(8,17),(9,64)],[(1,90),(13,91)])
        else
          (3,4,55,0,[(5,16),(7,2),(8,17),(9,2)],[(1,92),(7,7)])
  else
    bif i.blt 60 then
      bif i.blt 58 then
        bif i.blt 57 then
          (4,1,53,1402,[(5,4),(7,64),(8,34),(9,256)],[(1,93),(5,5)])
        else
          (8,1,30,1494,[(5,2),(7,8),(8,34),(9,8)],[(1,9),(3,94),(9,9)])
      else
        bif i.blt 59 then
          (2,1,70,1454,[(5,1),(7,1),(8,34),(9,128)],[(1,95),(3,9)])
        else
          (2,13,64,1598,[(5,4),(7,32),(8,34),(9,2)],[(1,96),(3,9),(5,5),(15,5)])
    else
      bif i.blt 62 then
        bif i.blt 61 then
          (4,1,44,6,[(5,1),(7,4),(8,34),(9,4)],[(1,5),(5,97)])
        else
          (1,1,42,1436,[(5,8),(7,1),(8,68),(9,1)],[(1,8),(2,98)])
      else
        bif i.blt 63 then
          (1,3,39,1508,[(5,16),(7,64),(8,17),(9,64)],[(1,8),(2,8),(4,99)])
        else
          (1,1,59,1488,[(5,2),(7,2),(8,68),(9,256)],[(1,8),(2,100)])

private def table64 (i : Nat) : JumpBox :=
  bif i.blt 72 then
    bif i.blt 68 then
      bif i.blt 66 then
        bif i.blt 65 then
          (13,1,53,1632,[(5,8),(7,64),(8,68),(9,4)],[(1,8),(2,101),(7,7),(14,7)])
        else
          (1,5,73,0,[(5,1),(7,1),(8,68),(9,128)],[(1,8),(2,102),(3,8),(6,9)])
      else
        bif i.blt 67 then
          (1,2,41,1460,[(5,1),(7,4),(8,17),(9,4)],[(1,103),(3,9)])
        else
          (3,4,58,1512,[(5,8),(7,8),(8,17),(9,2)],[(1,104),(7,7)])
    else
      bif i.blt 70 then
        bif i.blt 69 then
          (1,2,58,1512,[(5,8),(7,8),(8,17),(9,2)],[(1,105),(3,9)])
        else
          (1,2,52,1656,[(5,1),(7,2),(8,17),(9,16)],[(1,106),(3,9)])
      else
        bif i.blt 71 then
          (5,2,72,0,[(5,4),(7,4),(8,17),(9,1)],[(1,107),(7,7)])
        else
          (2,1,30,1494,[(5,2),(7,8),(8,34),(9,8)],[(1,9),(3,94)])
  else
    bif i.blt 76 then
      bif i.blt 74 then
        bif i.blt 73 then
          (4,1,47,1546,[(5,16),(7,16),(8,34),(9,4)],[(1,108),(5,5)])
        else
          (2,1,47,1546,[(5,16),(7,16),(8,34),(9,4)],[(1,108),(3,9)])
      else
        bif i.blt 75 then
          (2,1,41,1690,[(5,2),(7,4),(8,34),(9,32)],[(1,109),(3,9)])
        else
          (2,1,61,0,[(5,8),(7,8),(8,34),(9,2)],[(1,110),(3,9)])
    else
      bif i.blt 78 then
        bif i.blt 77 then
          (1,1,36,1580,[(5,1),(7,32),(8,68),(9,8)],[(1,8),(2,111)])
        else
          (1,1,30,1724,[(5,4),(7,8),(8,68),(9,64)],[(1,8),(2,112)])
      else
        bif i.blt 79 then
          (1,1,50,0,[(5,16),(7,16),(8,68),(9,4)],[(1,8),(2,113)])
        else
          (1,2,35,1604,[(5,4),(7,1),(8,17),(9,32)],[(1,114),(3,9)])

private def table80 (i : Nat) : JumpBox :=
  bif i.blt 88 then
    bif i.blt 84 then
      bif i.blt 82 then
        bif i.blt 81 then
          (1,2,29,1748,[(5,16),(7,32),(8,17),(9,256)],[(1,115),(3,9)])
        else
          (1,2,49,12,[(5,2),(7,64),(8,17),(9,16)],[(1,116),(3,9)])
      else
        bif i.blt 83 then
          (2,1,24,1638,[(5,8),(7,2),(8,34),(9,64)],[(1,9),(3,117)])
        else
          (2,1,18,1782,[(5,1),(7,64),(8,34),(9,1)],[(1,9),(3,118)])
    else
      bif i.blt 86 then
        bif i.blt 85 then
          (2,1,38,46,[(5,4),(7,1),(8,34),(9,32)],[(1,119),(3,9)])
        else
          (1,3,33,1652,[(5,2),(7,16),(8,17),(9,1)],[(1,8),(2,8),(4,120)])
      else
        bif i.blt 87 then
          (1,3,27,1796,[(5,8),(7,4),(8,17),(9,8)],[(1,8),(2,8),(4,121)])
        else
          (1,1,27,80,[(5,8),(7,2),(8,68),(9,64)],[(1,8),(2,122)])
  else
    bif i.blt 92 then
      bif i.blt 90 then
        bif i.blt 89 then
          (3,4,52,1656,[(5,1),(7,2),(8,17),(9,16)],[(1,123),(7,7)])
        else
          (3,4,46,1800,[(5,4),(7,64),(8,17),(9,128)],[(1,124),(7,7)])
      else
        bif i.blt 91 then
          (1,2,26,104,[(5,1),(7,8),(8,17),(9,256)],[(1,125),(3,9)])
        else
          (4,1,41,1690,[(5,2),(7,4),(8,34),(9,32)],[(1,109),(5,5)])
    else
      bif i.blt 94 then
        bif i.blt 93 then
          (4,1,35,1834,[(5,8),(7,1),(8,34),(9,256)],[(1,126),(5,5)])
        else
          (2,1,15,138,[(5,2),(7,16),(8,34),(9,1)],[(1,9),(3,127)])
      else
        bif i.blt 95 then
          (1,1,24,1868,[(5,16),(7,2),(8,68),(9,1)],[(1,8),(2,128)])
        else
          (1,3,24,152,[(5,16),(7,1),(8,17),(9,8)],[(1,8),(2,8),(4,129)])

private def table96 (i : Nat) : JumpBox :=
  bif i.blt 104 then
    bif i.blt 100 then
      bif i.blt 98 then
        bif i.blt 97 then
          (1,2,23,1892,[(5,2),(7,8),(8,17),(9,4)],[(1,130),(3,9)])
        else
          (3,4,43,156,[(5,8),(7,16),(8,17),(9,128)],[(1,131),(7,7)])
      else
        bif i.blt 99 then
          (2,1,12,1926,[(5,4),(7,16),(8,34),(9,8)],[(1,9),(3,132)])
        else
          (4,1,32,190,[(5,16),(7,32),(8,34),(9,256)],[(1,133),(5,5)])
    else
      bif i.blt 102 then
        bif i.blt 101 then
          (1,3,21,1940,[(5,1),(7,1),(8,17),(9,64)],[(1,8),(2,8),(4,134)])
        else
          (1,1,21,224,[(5,1),(7,64),(8,68),(9,1)],[(1,8),(2,135)])
      else
        bif i.blt 103 then
          (3,4,40,1944,[(5,16),(7,16),(8,17),(9,2)],[(1,136),(7,7)])
        else
          (1,2,20,248,[(5,4),(7,2),(8,17),(9,4)],[(1,137),(3,9)])
  else
    bif i.blt 108 then
      bif i.blt 106 then
        bif i.blt 105 then
          (4,1,29,1978,[(5,1),(7,32),(8,34),(9,4)],[(1,5),(5,138)])
        else
          (2,1,9,282,[(5,8),(7,4),(8,34),(9,8)],[(1,9),(3,139)])
      else
        bif i.blt 107 then
          (1,5,58,1972,[(5,1),(7,8),(8,68),(9,128)],[(1,8),(2,140),(3,8),(6,9)])
        else
          (1,3,18,296,[(5,2),(7,32),(8,17),(9,64)],[(1,8),(2,8),(4,141)])
    else
      bif i.blt 110 then
        bif i.blt 109 then
          (5,2,57,1996,[(5,4),(7,32),(8,17),(9,1)],[(1,142),(7,7)])
        else
          (3,4,37,300,[(5,1),(7,4),(8,17),(9,2)],[(1,143),(7,7)])
      else
        bif i.blt 111 then
          (2,1,46,2030,[(5,8),(7,64),(8,34),(9,2)],[(1,144),(3,9)])
        else
          (4,1,26,334,[(5,2),(7,8),(8,34),(9,4)],[(1,145),(5,5)])

private def table112 (i : Nat) : JumpBox :=
  bif i.blt 120 then
    bif i.blt 116 then
      bif i.blt 114 then
        bif i.blt 113 then
          (1,1,35,2064,[(5,16),(7,1),(8,68),(9,4)],[(1,8),(2,146)])
        else
          (1,1,15,368,[(5,4),(7,16),(8,68),(9,8)],[(1,8),(2,147)])
      else
        bif i.blt 115 then
          (1,2,34,2088,[(5,2),(7,4),(8,17),(9,16)],[(1,148),(3,9)])
        else
          (1,2,14,392,[(5,16),(7,64),(8,17),(9,32)],[(1,149),(3,9)])
    else
      bif i.blt 118 then
        bif i.blt 117 then
          (2,1,23,2122,[(5,4),(7,8),(8,34),(9,32)],[(1,150),(3,9)])
        else
          (2,1,3,426,[(5,1),(7,1),(8,34),(9,64)],[(1,9),(3,151)])
      else
        bif i.blt 119 then
          (1,1,12,2156,[(5,8),(7,16),(8,68),(9,64)],[(1,8),(2,152)])
        else
          (1,3,12,440,[(5,8),(7,8),(8,17),(9,1)],[(1,8),(2,8),(4,153)])
  else
    bif i.blt 124 then
      bif i.blt 122 then
        bif i.blt 121 then
          (1,2,11,2180,[(5,1),(7,64),(8,17),(9,256)],[(1,154),(3,9)])
        else
          (3,4,31,444,[(5,4),(7,1),(8,17),(9,16)],[(1,7),(7,155)])
      else
        bif i.blt 123 then
          (2,1,0,2214,[(5,2),(7,1),(8,34),(9,1)],[(1,9),(3,156)])
        else
          (4,7,80,418,[(5,16),(7,1),(8,136),(9,4)],[(1,157),(11,158)])
    else
      bif i.blt 126 then
        bif i.blt 125 then
          (1,3,0,2228,[(5,16),(7,8),(8,17),(9,8)],[(1,8),(2,8),(4,159)])
        else
          (7,1,69,56,[(5,1),(7,2),(8,17),(9,8)],[(1,8),(2,8),(4,160),(8,161)])
      else
        bif i.blt 127 then
          (7,11,106,352,[(5,1),(7,16),(8,68),(9,16),(11,1919)],[(1,8),(2,162),(3,8),(6,9),(9,8),(18,9)])
        else
          (3,4,0,2232,[(5,8),(7,1),(8,17),(9,128)],[(1,7),(7,163)])

private def table128 (i : Nat) : JumpBox :=
  bif i.blt 136 then
    bif i.blt 132 then
      bif i.blt 130 then
        bif i.blt 129 then
          (1,4,88,0,[(5,16),(7,32),(8,17),(9,128)],[(1,164),(5,5)])
        else
          (1,8,65,20,[(5,8),(7,4),(8,17),(9,4)],[(1,165),(3,9),(9,9)])
      else
        bif i.blt 131 then
          (11,2,105,376,[(5,4),(7,64),(8,17),(9,64),(11,1535)],[(1,166),(13,167)])
        else
          (4,7,11,2206,[(5,1),(7,1),(8,136),(9,32)],[(1,168),(11,169)])
    else
      bif i.blt 134 then
        bif i.blt 133 then
          (4,1,77,6,[(5,1),(7,64),(8,34),(9,256)],[(1,5),(5,170)])
        else
          (8,1,54,54,[(5,16),(7,8),(8,34),(9,8)],[(1,9),(3,171),(9,9)])
      else
        bif i.blt 135 then
          (2,1,94,14,[(5,8),(7,1),(8,34),(9,128)],[(1,172),(3,9)])
        else
          (2,13,25,290,[(5,1),(7,32),(8,34),(9,2),(11,2046)],[(1,5),(3,5),(5,173),(15,9)])
  else
    bif i.blt 140 then
      bif i.blt 138 then
        bif i.blt 137 then
          (7,1,0,2240,[(5,2),(7,2),(8,17),(9,64),(11,2045)],[(1,8),(2,8),(4,174),(8,175)])
        else
          (7,11,85,1744,[(5,2),(7,16),(8,68),(9,128)],[(1,8),(2,176),(3,8),(6,9),(9,8),(18,9)])
      else
        bif i.blt 139 then
          (1,5,106,0,[(5,1),(7,16),(8,68),(9,16)],[(1,8),(2,177),(3,8),(6,9)])
        else
          (1,3,63,68,[(5,4),(7,64),(8,17),(9,64)],[(1,8),(2,8),(4,178)])
    else
      bif i.blt 142 then
        bif i.blt 141 then
          (1,1,83,48,[(5,16),(7,2),(8,68),(9,256)],[(1,8),(2,179)])
        else
          (13,5,54,284,[(5,1),(7,8),(8,68),(9,64),(11,2015)],[(1,8),(2,9),(3,8),(6,180),(9,8),(18,9)])
      else
        bif i.blt 143 then
          (1,4,0,2244,[(5,1),(7,32),(8,1),(9,2),(11,2015)],[(1,5),(5,181)])
        else
          (1,8,44,1544,[(5,16),(7,4),(8,17),(9,32)],[(1,182),(3,9),(9,9)])

private def table144 (i : Nat) : JumpBox :=
  bif i.blt 152 then
    bif i.blt 148 then
      bif i.blt 146 then
        bif i.blt 145 then
          (11,2,84,1768,[(5,8),(7,64),(8,17),(9,1)],[(1,183),(13,184)])
        else
          (5,2,105,0,[(5,4),(7,64),(8,17),(9,64)],[(1,166),(7,7)])
      else
        bif i.blt 147 then
          (3,4,82,72,[(5,2),(7,8),(8,17),(9,2)],[(1,185),(7,7)])
        else
          (1,2,82,72,[(5,2),(7,8),(8,17),(9,2)],[(1,186),(3,9)])
    else
      bif i.blt 150 then
        bif i.blt 149 then
          (5,6,93,268,[(5,2),(7,4),(8,17),(9,8),(11,2046)],[(1,187),(11,11)])
        else
          (4,5,0,2238,[(5,1),(7,8),(8,32),(9,64),(11,1023)],[(1,9),(3,188),(9,9)])
      else
        bif i.blt 151 then
          (8,1,33,1578,[(5,1),(7,8),(8,34),(9,64)],[(1,9),(3,189),(9,9)])
        else
          (2,1,73,1538,[(5,16),(7,1),(8,34),(9,2)],[(1,190),(3,9)])
  else
    bif i.blt 156 then
      bif i.blt 154 then
        bif i.blt 153 then
          (2,13,67,1682,[(5,2),(7,32),(8,34),(9,16)],[(1,191),(3,9),(5,5),(15,5)])
        else
          (4,1,71,106,[(5,4),(7,16),(8,34),(9,4)],[(1,192),(5,5)])
      else
        bif i.blt 155 then
          (2,1,71,106,[(5,4),(7,16),(8,34),(9,4)],[(1,192),(3,9)])
        else
          (6,1,82,302,[(5,4),(7,8),(8,34),(9,16)],[(1,193),(7,7)])
    else
      bif i.blt 158 then
        bif i.blt 157 then
          (5,3,0,2252,[(5,8),(7,64),(8,1),(9,1),(11,2043)],[(1,8),(2,8),(4,8),(8,194)])
        else
          (1,3,42,1592,[(5,8),(7,64),(8,17),(9,1)],[(1,8),(2,8),(4,195)])
      else
        bif i.blt 159 then
          (1,1,62,1572,[(5,1),(7,2),(8,68),(9,4)],[(1,8),(2,196)])
        else
          (13,1,56,1716,[(5,4),(7,64),(8,68),(9,32)],[(1,8),(2,197),(7,7),(14,7)])

private def table160 (i : Nat) : JumpBox :=
  bif i.blt 168 then
    bif i.blt 164 then
      bif i.blt 162 then
        bif i.blt 161 then
          (1,1,60,140,[(5,8),(7,32),(8,68),(9,8)],[(1,8),(2,198)])
        else
          (1,1,71,336,[(5,8),(7,16),(8,68),(9,32)],[(1,8),(2,199)])
      else
        bif i.blt 163 then
          (3,8,11,2216,[(5,2),(7,1),(8,17),(9,256),(11,1023)],[(1,200),(11,201)])
        else
          (3,4,61,1596,[(5,4),(7,8),(8,17),(9,16)],[(1,202),(7,7)])
    else
      bif i.blt 166 then
        bif i.blt 165 then
          (1,2,61,1596,[(5,4),(7,8),(8,17),(9,16)],[(1,203),(3,9)])
        else
          (1,2,55,1740,[(5,16),(7,2),(8,17),(9,128)],[(1,204),(3,9)])
      else
        bif i.blt 167 then
          (1,2,59,164,[(5,1),(7,1),(8,17),(9,32)],[(1,205),(3,9)])
        else
          (1,2,70,360,[(5,1),(7,64),(8,17),(9,128)],[(1,206),(3,9)])
  else
    bif i.blt 172 then
      bif i.blt 170 then
        bif i.blt 169 then
          (8,1,0,1854,[(5,4),(7,2),(8,34),(9,1),(11,2046)],[(1,9),(3,9),(9,207)])
        else
          (8,11,64,2150,[(5,4),(7,16),(8,136),(9,2)],[(1,208),(19,209)])
      else
        bif i.blt 171 then
          (4,1,50,1630,[(5,8),(7,16),(8,34),(9,32)],[(1,210),(5,5)])
        else
          (2,1,50,1630,[(5,8),(7,16),(8,34),(9,32)],[(1,210),(3,9)])
    else
      bif i.blt 174 then
        bif i.blt 173 then
          (2,1,44,1774,[(5,1),(7,4),(8,34),(9,256)],[(1,211),(3,9)])
        else
          (2,1,48,198,[(5,2),(7,2),(8,34),(9,64)],[(1,9),(3,212)])
      else
        bif i.blt 175 then
          (2,1,59,394,[(5,2),(7,1),(8,34),(9,256)],[(1,213),(3,9)])
        else
          (1,9,33,1808,[(5,2),(7,8),(8,68),(9,1),(11,1535)],[(1,8),(2,214),(5,5),(10,5)])

private def table176 (i : Nat) : JumpBox :=
  bif i.blt 184 then
    bif i.blt 180 then
      bif i.blt 178 then
        bif i.blt 177 then
          (11,1,53,1788,[(5,8),(7,32),(8,17),(9,4)],[(1,8),(2,8),(3,8),(4,215),(6,8),(12,9)])
        else
          (11,19,44,2004,[(5,2),(7,4),(8,68),(9,4)],[(1,8),(2,216),(3,8),(5,5),(6,9),(10,5),(15,5),(30,5)])
      else
        bif i.blt 179 then
          (1,1,39,1664,[(5,16),(7,32),(8,68),(9,64)],[(1,8),(2,217)])
        else
          (1,1,33,1808,[(5,2),(7,8),(8,68),(9,1)],[(1,8),(2,218)])
    else
      bif i.blt 182 then
        bif i.blt 181 then
          (1,3,57,212,[(5,16),(7,16),(8,17),(9,1)],[(1,8),(2,8),(4,219)])
        else
          (1,1,48,428,[(5,4),(7,2),(8,68),(9,1)],[(1,8),(2,220)])
      else
        bif i.blt 183 then
          (9,2,32,1832,[(5,8),(7,32),(8,17),(9,4),(11,2046)],[(1,221),(11,11)])
        else
          (1,4,72,1792,[(5,4),(7,4),(8,17),(9,64)],[(1,222),(5,5)])
  else
    bif i.blt 188 then
      bif i.blt 186 then
        bif i.blt 185 then
          (19,2,43,2028,[(5,8),(7,16),(8,17),(9,16)],[(1,223),(3,9),(7,7),(21,7)])
        else
          (1,2,38,1688,[(5,2),(7,1),(8,17),(9,256)],[(1,224),(3,9)])
      else
        bif i.blt 187 then
          (1,2,32,1832,[(5,8),(7,32),(8,17),(9,4)],[(1,221),(3,9)])
        else
          (3,4,76,216,[(5,8),(7,2),(8,17),(9,16)],[(1,225),(7,7)])
    else
      bif i.blt 190 then
        bif i.blt 189 then
          (1,2,47,452,[(5,16),(7,8),(8,17),(9,4)],[(1,226),(3,9)])
        else
          (2,1,21,1866,[(5,16),(7,64),(8,34),(9,8)],[(1,9),(3,227)])
      else
        bif i.blt 191 then
          (4,1,61,1826,[(5,8),(7,8),(8,34),(9,128)],[(1,228),(5,5)])
        else
          (2,1,32,2062,[(5,16),(7,32),(8,34),(9,32)],[(1,229),(3,9)])

private def table192 (i : Nat) : JumpBox :=
  bif i.blt 200 then
    bif i.blt 196 then
      bif i.blt 194 then
        bif i.blt 193 then
          (2,1,27,1722,[(5,4),(7,2),(8,34),(9,1)],[(1,9),(3,230)])
        else
          (4,1,65,250,[(5,16),(7,4),(8,34),(9,32)],[(1,231),(5,5)])
      else
        bif i.blt 195 then
          (2,1,36,486,[(5,1),(7,16),(8,34),(9,8)],[(1,9),(3,232)])
        else
          (1,3,30,1880,[(5,4),(7,4),(8,17),(9,64)],[(1,8),(2,8),(4,233)])
    else
      bif i.blt 198 then
        bif i.blt 197 then
          (1,1,50,1860,[(5,16),(7,16),(8,68),(9,256)],[(1,8),(2,234)])
        else
          (1,1,21,2096,[(5,1),(7,64),(8,68),(9,64)],[(1,8),(2,235)])
      else
        bif i.blt 199 then
          (1,3,36,1736,[(5,1),(7,16),(8,17),(9,8)],[(1,8),(2,8),(4,236)])
        else
          (1,1,54,284,[(5,1),(7,8),(8,68),(9,64)],[(1,8),(2,237)])
  else
    bif i.blt 204 then
      bif i.blt 202 then
        bif i.blt 201 then
          (1,3,45,500,[(5,8),(7,1),(8,17),(9,64)],[(1,8),(2,8),(4,238)])
        else
          (3,4,49,1884,[(5,2),(7,64),(8,17),(9,2)],[(1,239),(7,7)])
      else
        bif i.blt 203 then
          (1,2,49,1884,[(5,2),(7,64),(8,17),(9,2)],[(1,240),(3,9)])
        else
          (1,2,20,2120,[(5,4),(7,2),(8,17),(9,256)],[(1,241),(3,9)])
    else
      bif i.blt 206 then
        bif i.blt 205 then
          (3,4,55,1740,[(5,16),(7,2),(8,17),(9,128)],[(1,242),(7,7)])
        else
          (1,2,53,308,[(5,4),(7,32),(8,17),(9,256)],[(1,243),(3,9)])
      else
        bif i.blt 207 then
          (3,4,64,504,[(5,4),(7,16),(8,17),(9,2)],[(1,244),(7,7)])
        else
          (4,1,38,1918,[(5,4),(7,1),(8,34),(9,4)],[(1,245),(5,5)])

private def table208 (i : Nat) : JumpBox :=
  bif i.blt 216 then
    bif i.blt 212 then
      bif i.blt 210 then
        bif i.blt 209 then
          (2,1,38,1918,[(5,4),(7,1),(8,34),(9,4)],[(1,245),(3,9)])
        else
          (2,1,9,2154,[(5,8),(7,4),(8,34),(9,1)],[(1,9),(3,246)])
      else
        bif i.blt 211 then
          (4,1,44,1774,[(5,1),(7,4),(8,34),(9,256)],[(1,5),(5,247)])
        else
          (2,1,42,342,[(5,8),(7,64),(8,34),(9,1)],[(1,9),(3,248)])
    else
      bif i.blt 214 then
        bif i.blt 213 then
          (4,1,53,538,[(5,8),(7,32),(8,34),(9,4)],[(1,249),(5,5)])
        else
          (1,1,27,1952,[(5,8),(7,2),(8,68),(9,8)],[(1,8),(2,250)])
      else
        bif i.blt 215 then
          (1,3,18,2168,[(5,2),(7,32),(8,17),(9,8)],[(1,8),(2,8),(4,251)])
        else
          (1,5,73,1768,[(5,1),(7,1),(8,68),(9,16)],[(1,8),(2,252),(3,8),(6,9)])
  else
    bif i.blt 220 then
      bif i.blt 218 then
        bif i.blt 217 then
          (1,3,51,356,[(5,2),(7,4),(8,17),(9,8)],[(1,8),(2,8),(4,253)])
        else
          (1,1,42,572,[(5,16),(7,64),(8,68),(9,8)],[(1,8),(2,254)])
      else
        bif i.blt 219 then
          (1,2,26,1976,[(5,1),(7,8),(8,17),(9,32)],[(1,255),(3,9)])
        else
          (3,4,37,2172,[(5,1),(7,4),(8,17),(9,128)],[(1,256),(7,7)])
    else
      bif i.blt 222 then
        bif i.blt 221 then
          (5,2,72,1792,[(5,4),(7,4),(8,17),(9,64)],[(1,257),(7,7)])
        else
          (3,4,70,360,[(5,1),(7,64),(8,17),(9,128)],[(1,258),(7,7)])
      else
        bif i.blt 223 then
          (1,2,41,596,[(5,2),(7,2),(8,17),(9,32)],[(1,259),(3,9)])
        else
          (2,1,15,2010,[(5,2),(7,16),(8,34),(9,64)],[(1,9),(3,260)])

private def table224 (i : Nat) : JumpBox :=
  bif i.blt 232 then
    bif i.blt 228 then
      bif i.blt 226 then
        bif i.blt 225 then
          (4,1,26,2206,[(5,2),(7,8),(8,34),(9,256)],[(1,261),(5,5)])
        else
          (2,1,61,1826,[(5,8),(7,8),(8,34),(9,128)],[(1,228),(3,9)])
      else
        bif i.blt 227 then
          (4,1,59,394,[(5,2),(7,1),(8,34),(9,256)],[(1,213),(5,5)])
        else
          (2,1,30,630,[(5,4),(7,4),(8,34),(9,64)],[(1,9),(3,262)])
    else
      bif i.blt 230 then
        bif i.blt 229 then
          (1,3,24,2024,[(5,16),(7,1),(8,17),(9,1)],[(1,8),(2,8),(4,263)])
        else
          (1,1,15,2240,[(5,4),(7,16),(8,68),(9,1)],[(1,8),(2,264)])
      else
        bif i.blt 231 then
          (1,3,39,644,[(5,1),(7,32),(8,17),(9,1)],[(1,8),(2,8),(4,265)])
        else
          (3,4,43,2028,[(5,8),(7,16),(8,17),(9,16)],[(1,266),(7,7)])
  else
    bif i.blt 236 then
      bif i.blt 234 then
        bif i.blt 233 then
          (1,2,14,2264,[(5,16),(7,64),(8,17),(9,4)],[(1,267),(3,9)])
        else
          (3,4,58,648,[(5,16),(7,4),(8,17),(9,16)],[(1,268),(7,7)])
      else
        bif i.blt 235 then
          (4,1,32,2062,[(5,16),(7,32),(8,34),(9,32)],[(1,229),(5,5)])
        else
          (2,1,3,2298,[(5,1),(7,1),(8,34),(9,8)],[(1,9),(3,269)])
    else
      bif i.blt 238 then
        bif i.blt 237 then
          (4,1,47,682,[(5,1),(7,8),(8,34),(9,32)],[(1,5),(5,270)])
        else
          (1,3,12,2312,[(5,8),(7,8),(8,17),(9,64)],[(1,8),(2,8),(4,271)])
      else
        bif i.blt 239 then
          (1,5,76,676,[(5,1),(7,2),(8,68),(9,2)],[(1,8),(2,272),(3,8),(6,9)])
        else
          (3,4,31,2316,[(5,4),(7,1),(8,17),(9,2)],[(1,7),(7,273)])

private def table240 (i : Nat) : JumpBox :=
  bif i.blt 248 then
    bif i.blt 244 then
      bif i.blt 242 then
        bif i.blt 241 then
          (5,2,75,700,[(5,4),(7,8),(8,17),(9,8)],[(1,274),(7,7)])
        else
          (4,7,80,2290,[(5,16),(7,1),(8,136),(9,256)],[(1,275),(11,276)])
      else
        bif i.blt 243 then
          (2,1,64,734,[(5,8),(7,16),(8,34),(9,16)],[(1,277),(3,9)])
        else
          (7,1,69,2324,[(5,1),(7,2),(8,17),(9,1)],[(1,8),(2,8),(4,278),(8,279)])
    else
      bif i.blt 246 then
        bif i.blt 245 then
          (7,11,106,1696,[(5,1),(7,16),(8,68),(9,2),(11,1919)],[(1,8),(2,280),(3,8),(6,9),(9,8),(18,9)])
        else
          (1,1,53,768,[(5,16),(7,32),(8,68),(9,32)],[(1,8),(2,281)])
      else
        bif i.blt 247 then
          (1,4,88,1272,[(5,16),(7,32),(8,17),(9,16)],[(1,282),(5,5)])
        else
          (1,8,11,2288,[(5,8),(7,4),(8,1),(9,256)],[(1,283),(3,9),(9,9)])
  else
    bif i.blt 252 then
      bif i.blt 250 then
        bif i.blt 249 then
          (11,2,105,1720,[(5,4),(7,64),(8,17),(9,8),(11,1535)],[(1,284),(13,285)])
        else
          (1,2,52,792,[(5,2),(7,1),(8,17),(9,128)],[(1,286),(3,9)])
      else
        bif i.blt 251 then
          (4,1,77,1306,[(5,1),(7,64),(8,34),(9,32)],[(1,5),(5,287)])
        else
          (8,1,0,2322,[(5,16),(7,8),(8,2),(9,1)],[(1,9),(3,9),(9,288)])
    else
      bif i.blt 254 then
        bif i.blt 253 then
          (2,1,94,1358,[(5,8),(7,1),(8,34),(9,16)],[(1,289),(3,9)])
        else
          (2,13,25,1634,[(5,1),(7,32),(8,34),(9,128),(11,2046)],[(1,5),(3,5),(5,290),(15,9)])
      else
        bif i.blt 255 then
          (2,1,41,826,[(5,4),(7,2),(8,34),(9,256)],[(1,291),(3,9)])
        else
          (1,5,106,1300,[(5,1),(7,16),(8,68),(9,2)],[(1,8),(2,292),(3,8),(6,9)])

private def table256 (i : Nat) : JumpBox :=
  bif i.blt 264 then
    bif i.blt 260 then
      bif i.blt 258 then
        bif i.blt 257 then
          (1,9,60,2276,[(5,8),(7,32),(8,4),(9,1)],[(1,8),(2,293),(5,5),(10,5)])
        else
          (1,1,83,1392,[(5,16),(7,2),(8,68),(9,32)],[(1,8),(2,294)])
      else
        bif i.blt 259 then
          (13,5,54,1628,[(5,1),(7,8),(8,68),(9,8),(11,2015)],[(1,8),(2,9),(3,8),(6,295),(9,8),(18,9)])
        else
          (1,1,30,860,[(5,8),(7,4),(8,68),(9,1)],[(1,8),(2,296)])
    else
      bif i.blt 262 then
        bif i.blt 261 then
          (5,2,105,1324,[(5,4),(7,64),(8,17),(9,8)],[(1,284),(7,7)])
        else
          (9,2,59,2300,[(5,1),(7,1),(8,16),(9,4)],[(1,297),(11,298)])
      else
        bif i.blt 263 then
          (1,2,82,1416,[(5,2),(7,8),(8,17),(9,128)],[(1,299),(3,9)])
        else
          (5,6,93,1612,[(5,2),(7,4),(8,17),(9,1),(11,2046)],[(1,300),(11,11)])
  else
    bif i.blt 268 then
      bif i.blt 266 then
        bif i.blt 265 then
          (1,2,29,884,[(5,1),(7,16),(8,17),(9,4)],[(1,301),(3,9)])
        else
          (2,1,48,1542,[(5,2),(7,2),(8,34),(9,8)],[(1,9),(3,302)])
      else
        bif i.blt 267 then
          (2,11,85,2234,[(5,2),(7,16),(8,128),(9,16)],[(1,303),(13,304)])
        else
          (2,1,71,1450,[(5,4),(7,16),(8,34),(9,256)],[(1,305),(3,9)])
    else
      bif i.blt 270 then
        bif i.blt 269 then
          (6,1,82,1646,[(5,4),(7,8),(8,34),(9,2)],[(1,306),(7,7)])
        else
          (2,1,18,918,[(5,2),(7,32),(8,34),(9,8)],[(1,9),(3,307)])
      else
        bif i.blt 271 then
          (1,3,57,1556,[(5,16),(7,16),(8,17),(9,64)],[(1,8),(2,8),(4,308)])
        else
          (11,1,74,1608,[(5,4),(7,32),(8,17),(9,32)],[(1,8),(2,8),(3,8),(4,309),(6,8),(12,9)])

private def table272 (i : Nat) : JumpBox :=
  bif i.blt 280 then
    bif i.blt 276 then
      bif i.blt 274 then
        bif i.blt 273 then
          (11,13,68,2148,[(5,16),(7,8),(8,16),(9,256)],[(1,8),(2,8),(3,8),(4,310),(6,8),(8,8),(12,9),(24,8)])
        else
          (1,1,60,1484,[(5,8),(7,32),(8,68),(9,1)],[(1,8),(2,311)])
      else
        bif i.blt 275 then
          (1,1,71,1680,[(5,8),(7,16),(8,68),(9,4)],[(1,8),(2,312)])
        else
          (1,3,27,932,[(5,16),(7,2),(8,17),(9,64)],[(1,8),(2,8),(4,313)])
    else
      bif i.blt 278 then
        bif i.blt 277 then
          (3,4,76,1560,[(5,8),(7,2),(8,17),(9,2)],[(1,314),(7,7)])
        else
          (1,4,93,1612,[(5,2),(7,4),(8,17),(9,1)],[(1,315),(5,5)])
      else
        bif i.blt 279 then
          (13,4,87,2152,[(5,8),(7,1),(8,17),(9,8)],[(1,316),(17,317)])
        else
          (1,2,59,1508,[(5,1),(7,1),(8,17),(9,4)],[(1,297),(3,9)])
  else
    bif i.blt 284 then
      bif i.blt 282 then
        bif i.blt 281 then
          (1,2,70,1704,[(5,1),(7,64),(8,17),(9,16)],[(1,318),(3,9)])
        else
          (3,4,46,936,[(5,8),(7,32),(8,17),(9,2)],[(1,319),(7,7)])
      else
        bif i.blt 283 then
          (4,1,65,1594,[(5,16),(7,4),(8,34),(9,4)],[(1,320),(5,5)])
        else
          (4,1,82,1646,[(5,4),(7,8),(8,34),(9,2)],[(1,306),(5,5)])
    else
      bif i.blt 286 then
        bif i.blt 285 then
          (4,1,76,1790,[(5,16),(7,2),(8,34),(9,16)],[(1,321),(5,5)])
        else
          (4,17,47,2026,[(5,1),(7,8),(8,34),(9,4)],[(1,322),(3,9),(7,7),(21,7)])
      else
        bif i.blt 287 then
          (2,1,59,1738,[(5,2),(7,1),(8,34),(9,32)],[(1,323),(3,9)])
        else
          (4,1,35,970,[(5,16),(7,64),(8,34),(9,4)],[(1,324),(5,5)])

private def table288 (i : Nat) : JumpBox :=
  bif i.blt 296 then
    bif i.blt 292 then
      bif i.blt 290 then
        bif i.blt 289 then
          (1,1,54,1628,[(5,1),(7,8),(8,68),(9,8)],[(1,8),(2,325)])
        else
          (1,1,65,1824,[(5,1),(7,4),(8,68),(9,32)],[(1,8),(2,326)])
      else
        bif i.blt 291 then
          (17,1,36,2060,[(5,2),(7,16),(8,68),(9,8)],[(1,8),(2,9),(3,8),(6,327),(9,8),(18,9)])
        else
          (1,1,48,1772,[(5,4),(7,2),(8,68),(9,64)],[(1,8),(2,328)])
    else
      bif i.blt 294 then
        bif i.blt 293 then
          (1,1,24,1004,[(5,1),(7,1),(8,68),(9,8)],[(1,8),(2,329)])
        else
          (1,2,53,1652,[(5,4),(7,32),(8,17),(9,32)],[(1,330),(3,9)])
      else
        bif i.blt 295 then
          (1,2,64,1848,[(5,4),(7,16),(8,17),(9,128)],[(1,331),(3,9)])
        else
          (1,6,75,2044,[(5,4),(7,8),(8,17),(9,1)],[(1,332),(7,7)])
  else
    bif i.blt 300 then
      bif i.blt 298 then
        bif i.blt 297 then
          (1,2,47,1796,[(5,16),(7,8),(8,17),(9,256)],[(1,333),(3,9)])
        else
          (1,2,23,1028,[(5,4),(7,4),(8,17),(9,32)],[(1,334),(3,9)])
      else
        bif i.blt 299 then
          (2,1,42,1686,[(5,8),(7,64),(8,34),(9,64)],[(1,9),(3,335)])
        else
          (2,1,53,1882,[(5,8),(7,32),(8,34),(9,256)],[(1,336),(3,9)])
    else
      bif i.blt 302 then
        bif i.blt 301 then
          (6,1,64,2078,[(5,8),(7,16),(8,34),(9,2)],[(1,337),(7,7)])
        else
          (2,1,36,1830,[(5,1),(7,16),(8,34),(9,1)],[(1,9),(3,338)])
      else
        bif i.blt 303 then
          (2,1,12,1062,[(5,8),(7,8),(8,34),(9,64)],[(1,9),(3,339)])
        else
          (1,3,51,1700,[(5,2),(7,4),(8,17),(9,1)],[(1,8),(2,8),(4,340)])

private def table304 (i : Nat) : JumpBox :=
  bif i.blt 312 then
    bif i.blt 308 then
      bif i.blt 306 then
        bif i.blt 305 then
          (1,1,42,1916,[(5,16),(7,64),(8,68),(9,1)],[(1,8),(2,341)])
        else
          (1,1,53,2112,[(5,16),(7,32),(8,68),(9,4)],[(1,8),(2,342)])
      else
        bif i.blt 307 then
          (1,3,45,1844,[(5,8),(7,1),(8,17),(9,8)],[(1,8),(2,8),(4,343)])
        else
          (1,3,21,1076,[(5,2),(7,64),(8,17),(9,1)],[(1,8),(2,8),(4,344)])
    else
      bif i.blt 310 then
        bif i.blt 309 then
          (3,4,70,1704,[(5,1),(7,64),(8,17),(9,16)],[(1,345),(7,7)])
        else
          (1,2,41,1940,[(5,2),(7,2),(8,17),(9,4)],[(1,346),(3,9)])
      else
        bif i.blt 311 then
          (1,2,52,2136,[(5,2),(7,1),(8,17),(9,16)],[(1,347),(3,9)])
        else
          (3,4,64,1848,[(5,4),(7,16),(8,17),(9,128)],[(1,348),(7,7)])
  else
    bif i.blt 316 then
      bif i.blt 314 then
        bif i.blt 313 then
          (3,4,40,1080,[(5,1),(7,8),(8,17),(9,16)],[(1,349),(7,7)])
        else
          (4,1,59,1738,[(5,2),(7,1),(8,34),(9,32)],[(1,323),(5,5)])
      else
        bif i.blt 315 then
          (2,1,30,1974,[(5,4),(7,4),(8,34),(9,8)],[(1,9),(3,350)])
        else
          (2,1,41,2170,[(5,4),(7,2),(8,34),(9,32)],[(1,351),(3,9)])
    else
      bif i.blt 318 then
        bif i.blt 317 then
          (4,1,53,1882,[(5,8),(7,32),(8,34),(9,256)],[(1,336),(5,5)])
        else
          (4,1,29,1114,[(5,2),(7,16),(8,34),(9,32)],[(1,352),(5,5)])
      else
        bif i.blt 319 then
          (1,3,39,1988,[(5,1),(7,32),(8,17),(9,64)],[(1,8),(2,8),(4,353)])
        else
          (1,1,30,2204,[(5,8),(7,4),(8,68),(9,64)],[(1,8),(2,354)])

private def table320 (i : Nat) : JumpBox :=
  bif i.blt 328 then
    bif i.blt 324 then
      bif i.blt 322 then
        bif i.blt 321 then
          (1,1,18,1148,[(5,4),(7,32),(8,68),(9,64)],[(1,8),(2,355)])
        else
          (3,4,58,1992,[(5,16),(7,4),(8,17),(9,2)],[(1,356),(7,7)])
      else
        bif i.blt 323 then
          (1,2,29,2228,[(5,1),(7,16),(8,17),(9,256)],[(1,357),(3,9)])
        else
          (1,2,17,1172,[(5,16),(7,1),(8,17),(9,256)],[(1,358),(3,9)])
    else
      bif i.blt 326 then
        bif i.blt 325 then
          (4,1,47,2026,[(5,1),(7,8),(8,34),(9,4)],[(1,5),(5,359)])
        else
          (2,1,18,2262,[(5,2),(7,32),(8,34),(9,1)],[(1,9),(3,360)])
      else
        bif i.blt 327 then
          (2,1,6,1206,[(5,1),(7,2),(8,34),(9,1)],[(1,9),(3,361)])
        else
          (1,5,76,2020,[(5,1),(7,2),(8,68),(9,128)],[(1,8),(2,362),(3,8),(6,9)])
  else
    bif i.blt 332 then
      bif i.blt 330 then
        bif i.blt 329 then
          (1,3,27,2276,[(5,16),(7,2),(8,17),(9,8)],[(1,8),(2,8),(4,363)])
        else
          (1,3,15,1220,[(5,8),(7,16),(8,17),(9,8)],[(1,8),(2,8),(4,364)])
      else
        bif i.blt 331 then
          (5,2,75,2044,[(5,4),(7,8),(8,17),(9,1)],[(1,365),(7,7)])
        else
          (3,4,46,2280,[(5,8),(7,32),(8,17),(9,128)],[(1,366),(7,7)])
    else
      bif i.blt 334 then
        bif i.blt 333 then
          (3,4,34,1224,[(5,4),(7,2),(8,17),(9,128)],[(1,367),(7,7)])
        else
          (2,1,64,2078,[(5,8),(7,16),(8,34),(9,2)],[(1,337),(3,9)])
      else
        bif i.blt 335 then
          (4,1,35,2314,[(5,16),(7,64),(8,34),(9,256)],[(1,368),(5,5)])
        else
          (4,1,23,1258,[(5,8),(7,4),(8,34),(9,256)],[(1,369),(5,5)])

private def table336 (i : Nat) : JumpBox :=
  bif i.blt 344 then
    bif i.blt 340 then
      bif i.blt 338 then
        bif i.blt 337 then
          (1,1,24,2348,[(5,1),(7,1),(8,68),(9,1)],[(1,8),(2,370)])
        else
          (1,1,12,1292,[(5,16),(7,8),(8,68),(9,1)],[(1,8),(2,371)])
      else
        bif i.blt 339 then
          (1,2,23,2372,[(5,4),(7,4),(8,17),(9,4)],[(1,372),(3,9)])
        else
          (1,2,11,1316,[(5,2),(7,32),(8,17),(9,4)],[(1,373),(3,9)])
    else
      bif i.blt 342 then
        bif i.blt 341 then
          (2,1,12,2406,[(5,8),(7,8),(8,34),(9,8)],[(1,9),(3,374)])
        else
          (2,1,0,1350,[(5,4),(7,64),(8,34),(9,8)],[(1,9),(3,375)])
      else
        bif i.blt 343 then
          (1,3,21,2420,[(5,2),(7,64),(8,17),(9,64)],[(1,8),(2,8),(4,376)])
        else
          (1,3,0,1364,[(5,1),(7,4),(8,17),(9,64)],[(1,8),(2,8),(4,377)])
  else
    bif i.blt 348 then
      bif i.blt 346 then
        bif i.blt 345 then
          (3,4,40,2424,[(5,1),(7,8),(8,17),(9,2)],[(1,378),(7,7)])
        else
          (3,4,11,1368,[(5,16),(7,64),(8,17),(9,2)],[(1,379),(7,7)])
      else
        bif i.blt 347 then
          (4,1,29,2458,[(5,2),(7,16),(8,34),(9,4)],[(1,380),(5,5)])
        else
          (4,1,0,1402,[(5,1),(7,1),(8,34),(9,4)],[(1,5),(5,381)])
    else
      bif i.blt 350 then
        bif i.blt 349 then
          (1,1,18,2492,[(5,4),(7,32),(8,68),(9,8)],[(1,8),(2,382)])
        else
          (1,5,1,1396,[(5,1),(7,32),(8,68),(9,128)],[(1,8),(2,383),(3,8),(6,9)])
      else
        bif i.blt 351 then
          (1,2,17,2516,[(5,16),(7,1),(8,17),(9,32)],[(1,384),(3,9)])
        else
          (5,2,0,1420,[(5,4),(7,1),(8,17),(9,1)],[(1,7),(7,385)])

private def table352 (i : Nat) : JumpBox :=
  bif i.blt 360 then
    bif i.blt 356 then
      bif i.blt 354 then
        bif i.blt 353 then
          (2,1,6,2550,[(5,1),(7,2),(8,34),(9,64)],[(1,9),(3,386)])
        else
          (2,7,28,1394,[(5,16),(7,1),(8,136),(9,128)],[(1,387),(3,9),(9,9)])
      else
        bif i.blt 355 then
          (1,3,15,2564,[(5,8),(7,16),(8,17),(9,1)],[(1,8),(2,8),(4,388)])
        else
          (7,1,17,1428,[(5,1),(7,2),(8,17),(9,256)],[(1,8),(2,8),(4,389),(8,390)])
    else
      bif i.blt 358 then
        bif i.blt 357 then
          (3,4,34,2568,[(5,4),(7,2),(8,17),(9,16)],[(1,391),(7,7)])
        else
          (1,4,36,1432,[(5,16),(7,32),(8,1),(9,8)],[(1,392),(5,5)])
      else
        bif i.blt 359 then
          (1,8,34,1128,[(5,8),(7,4),(8,1),(9,128)],[(1,393),(3,9),(9,9)])
        else
          (4,1,23,2602,[(5,8),(7,4),(8,34),(9,32)],[(1,394),(5,5)])
  else
    bif i.blt 364 then
      bif i.blt 362 then
        bif i.blt 361 then
          (4,1,25,1466,[(5,1),(7,64),(8,2),(9,16)],[(1,5),(5,395)])
        else
          (8,1,23,1162,[(5,16),(7,8),(8,2),(9,256)],[(1,396),(3,9),(9,9)])
      else
        bif i.blt 363 then
          (1,1,12,2636,[(5,16),(7,8),(8,68),(9,64)],[(1,8),(2,397)])
        else
          (1,5,54,1460,[(5,1),(7,16),(8,64),(9,1)],[(1,8),(2,9),(3,8),(6,398)])
    else
      bif i.blt 366 then
        bif i.blt 365 then
          (1,1,12,1196,[(5,1),(7,16),(8,4),(9,1)],[(1,8),(2,399)])
        else
          (1,2,11,2660,[(5,2),(7,32),(8,17),(9,256)],[(1,400),(3,9)])
      else
        bif i.blt 367 then
          (5,6,93,1444,[(5,2),(7,8),(8,16),(9,64)],[(1,401),(11,402)])
        else
          (1,2,11,1220,[(5,4),(7,64),(8,16),(9,4)],[(1,403),(3,9)])

private def table368 (i : Nat) : JumpBox :=
  bif i.blt 376 then
    bif i.blt 372 then
      bif i.blt 370 then
        bif i.blt 369 then
          (2,1,0,2694,[(5,4),(7,64),(8,34),(9,1)],[(1,9),(3,404)])
        else
          (6,1,82,686,[(5,4),(7,16),(8,34),(9,128)],[(1,405),(7,7)])
      else
        bif i.blt 371 then
          (6,11,11,1378,[(5,4),(7,1),(8,128),(9,256),(11,2015)],[(1,406),(17,407)])
        else
          (2,1,0,1254,[(5,8),(7,1),(8,32),(9,8)],[(1,9),(3,408)])
    else
      bif i.blt 374 then
        bif i.blt 373 then
          (1,3,0,2708,[(5,1),(7,4),(8,17),(9,8)],[(1,8),(2,8),(4,409)])
        else
          (1,1,71,720,[(5,8),(7,32),(8,68),(9,256)],[(1,8),(2,410)])
      else
        bif i.blt 375 then
          (11,1,0,1280,[(5,8),(7,2),(8,17),(9,1)],[(1,8),(2,8),(3,8),(4,9),(6,8),(12,411)])
        else
          (11,17,0,1252,[(5,16),(7,8),(8,1),(9,128),(11,2046)],[(1,8),(2,8),(4,412),(7,7),(14,7),(28,7)])
  else
    bif i.blt 380 then
      bif i.blt 378 then
        bif i.blt 377 then
          (1,3,0,1268,[(5,2),(7,8),(8,1),(9,64)],[(1,8),(2,8),(4,413)])
        else
          (3,4,11,2712,[(5,16),(7,64),(8,17),(9,128)],[(1,414),(7,7)])
      else
        bif i.blt 379 then
          (1,2,70,744,[(5,1),(7,1),(8,17),(9,2)],[(1,415),(3,9)])
        else
          (1,12,81,1204,[(5,1),(7,64),(8,17),(9,8)],[(1,416),(13,417)])
    else
      bif i.blt 382 then
        bif i.blt 381 then
          (17,4,0,1256,[(5,8),(7,1),(8,16),(9,4),(11,2031)],[(1,7),(3,7),(7,418),(21,9)])
        else
          (3,4,7,1272,[(5,1),(7,1),(8,16),(9,2)],[(1,7),(7,419)])
      else
        bif i.blt 383 then
          (4,1,0,2746,[(5,1),(7,1),(8,34),(9,256)],[(1,5),(5,420)])
        else
          (2,1,59,778,[(5,2),(7,2),(8,34),(9,4)],[(1,421),(3,9)])

private def table384 (i : Nat) : JumpBox :=
  bif i.blt 392 then
    bif i.blt 388 then
      bif i.blt 386 then
        bif i.blt 385 then
          (12,1,70,1238,[(5,2),(7,1),(8,34),(9,16)],[(1,422),(13,423)])
        else
          (12,13,64,1118,[(5,8),(7,32),(8,34),(9,128)],[(1,424),(5,5),(25,5)])
      else
        bif i.blt 387 then
          (4,7,21,1230,[(5,1),(7,1),(8,8),(9,1),(11,2046)],[(1,425),(11,11)])
        else
          (4,7,56,1246,[(5,4),(7,1),(8,8),(9,256)],[(1,426),(11,427)])
    else
      bif i.blt 390 then
        bif i.blt 389 then
          (1,5,1,2740,[(5,1),(7,32),(8,68),(9,16)],[(1,8),(2,428),(3,8),(6,9)])
        else
          (1,1,48,812,[(5,4),(7,4),(8,68),(9,8)],[(1,8),(2,429)])
      else
        bif i.blt 391 then
          (1,1,59,1008,[(5,4),(7,2),(8,68),(9,32)],[(1,8),(2,430)])
        else
          (1,13,53,1152,[(5,16),(7,64),(8,68),(9,256)],[(1,8),(2,431),(7,7),(14,7)])
  else
    bif i.blt 396 then
      bif i.blt 394 then
        bif i.blt 393 then
          (13,1,53,1152,[(5,16),(7,64),(8,68),(9,256)],[(1,8),(2,432),(7,7),(14,7)])
        else
          (7,1,10,1264,[(5,2),(7,2),(8,16),(9,2)],[(1,8),(2,8),(4,433),(8,8)])
      else
        bif i.blt 395 then
          (7,1,45,884,[(5,8),(7,2),(8,16),(9,1)],[(1,8),(2,8),(4,434),(8,8)])
        else
          (7,11,82,1180,[(5,8),(7,16),(8,68),(9,2)],[(1,8),(2,435),(3,8),(6,9),(9,8),(18,9)])
    else
      bif i.blt 398 then
        bif i.blt 397 then
          (5,2,0,2764,[(5,4),(7,1),(8,17),(9,64)],[(1,7),(7,436)])
        else
          (1,2,47,836,[(5,16),(7,16),(8,17),(9,32)],[(1,437),(3,9)])
      else
        bif i.blt 399 then
          (1,2,58,1032,[(5,16),(7,8),(8,17),(9,128)],[(1,438),(3,9)])
        else
          (13,2,52,1176,[(5,2),(7,2),(8,19),(9,2)],[(1,439),(3,9),(5,5),(15,5)])

private def table400 (i : Nat) : JumpBox :=
  bif i.blt 408 then
    bif i.blt 404 then
      bif i.blt 402 then
        bif i.blt 401 then
          (1,2,52,1176,[(5,2),(7,2),(8,19),(9,2)],[(1,439),(3,9)])
        else
          (1,4,29,1268,[(5,1),(7,32),(8,17),(9,32)],[(1,5),(5,440)])
      else
        bif i.blt 403 then
          (1,4,64,888,[(5,4),(7,32),(8,17),(9,16)],[(1,441),(5,5)])
        else
          (11,2,81,1204,[(5,1),(7,64),(8,17),(9,8)],[(1,442),(13,443)])
    else
      bif i.blt 406 then
        bif i.blt 405 then
          (2,7,28,2738,[(5,16),(7,1),(8,136),(9,16)],[(1,444),(3,9),(9,9)])
        else
          (2,1,36,870,[(5,1),(7,32),(8,34),(9,64)],[(1,9),(3,445)])
      else
        bif i.blt 407 then
          (2,1,47,1066,[(5,1),(7,16),(8,34),(9,256)],[(1,446),(3,9)])
        else
          (2,1,41,1210,[(5,4),(7,4),(8,38),(9,4)],[(1,33),(3,9)])
  else
    bif i.blt 412 then
      bif i.blt 410 then
        bif i.blt 409 then
          (4,5,58,1262,[(5,1),(7,8),(8,34),(9,2)],[(1,447),(3,9),(9,9)])
        else
          (4,1,53,922,[(5,8),(7,64),(8,34),(9,32)],[(1,448),(5,5)])
      else
        bif i.blt 411 then
          (2,1,70,974,[(5,2),(7,1),(8,34),(9,16)],[(1,422),(3,9)])
        else
          (2,13,64,1118,[(5,8),(7,32),(8,34),(9,128)],[(1,424),(3,9),(5,5),(15,5)])
    else
      bif i.blt 414 then
        bif i.blt 413 then
          (7,1,17,2772,[(5,1),(7,2),(8,17),(9,32)],[(1,8),(2,8),(4,449),(8,450)])
        else
          (1,3,45,884,[(5,8),(7,2),(8,17),(9,1)],[(1,8),(2,8),(4,451)])
      else
        bif i.blt 415 then
          (1,1,36,1100,[(5,2),(7,32),(8,68),(9,1)],[(1,8),(2,452)])
        else
          (5,1,47,1296,[(5,2),(7,16),(8,68),(9,4)],[(1,8),(2,453),(3,8),(6,9)])

private def table416 (i : Nat) : JumpBox :=
  bif i.blt 424 then
    bif i.blt 420 then
      bif i.blt 418 then
        bif i.blt 417 then
          (1,1,42,956,[(5,16),(7,1),(8,68),(9,64)],[(1,8),(2,454)])
        else
          (1,4,36,2776,[(5,16),(7,32),(8,1),(9,1)],[(1,455),(5,5)])
      else
        bif i.blt 419 then
          (1,8,34,2472,[(5,8),(7,4),(8,1),(9,16)],[(1,456),(3,9),(9,9)])
        else
          (3,4,64,888,[(5,4),(7,32),(8,17),(9,16)],[(1,441),(7,7)])
    else
      bif i.blt 422 then
        bif i.blt 421 then
          (1,2,35,1124,[(5,8),(7,1),(8,17),(9,4)],[(1,457),(3,9)])
        else
          (1,2,46,1320,[(5,8),(7,64),(8,17),(9,16)],[(1,458),(3,9)])
      else
        bif i.blt 423 then
          (1,2,41,980,[(5,2),(7,4),(8,17),(9,256)],[(1,459),(3,9)])
        else
          (4,1,25,2810,[(5,1),(7,64),(8,2),(9,2)],[(1,5),(5,460)])
  else
    bif i.blt 428 then
      bif i.blt 426 then
        bif i.blt 425 then
          (8,1,23,2506,[(5,16),(7,8),(8,2),(9,32)],[(1,461),(3,9),(9,9)])
        else
          (2,1,24,1158,[(5,16),(7,2),(8,34),(9,8)],[(1,9),(3,462)])
      else
        bif i.blt 427 then
          (2,1,35,1354,[(5,16),(7,1),(8,34),(9,32)],[(1,45),(3,9)])
        else
          (2,1,30,1014,[(5,4),(7,8),(8,34),(9,1)],[(1,9),(3,463)])
    else
      bif i.blt 430 then
        bif i.blt 429 then
          (1,5,54,2804,[(5,1),(7,16),(8,64),(9,64)],[(1,8),(2,9),(3,8),(6,464)])
        else
          (1,1,12,2540,[(5,1),(7,16),(8,4),(9,64)],[(1,8),(2,465)])
      else
        bif i.blt 431 then
          (1,3,33,1172,[(5,4),(7,16),(8,17),(9,64)],[(1,8),(2,8),(4,466)])
        else
          (1,3,39,1028,[(5,1),(7,64),(8,17),(9,8)],[(1,8),(2,8),(4,467)])

private def table432 (i : Nat) : JumpBox :=
  bif i.blt 440 then
    bif i.blt 436 then
      bif i.blt 434 then
        bif i.blt 433 then
          (5,6,93,2788,[(5,2),(7,8),(8,16),(9,8)],[(1,468),(11,469)])
        else
          (1,2,11,2564,[(5,4),(7,64),(8,16),(9,256)],[(1,470),(3,9)])
      else
        bif i.blt 435 then
          (3,4,52,1176,[(5,2),(7,2),(8,19),(9,2)],[(1,471),(7,7)])
        else
          (3,4,58,1032,[(5,16),(7,8),(8,17),(9,128)],[(1,472),(7,7)])
    else
      bif i.blt 438 then
        bif i.blt 437 then
          (6,1,82,2030,[(5,4),(7,16),(8,34),(9,16)],[(1,473),(7,7)])
        else
          (6,11,11,2722,[(5,4),(7,1),(8,128),(9,32),(11,2015)],[(1,474),(17,475)])
      else
        bif i.blt 439 then
          (2,1,0,2598,[(5,8),(7,1),(8,32),(9,1)],[(1,9),(3,476)])
        else
          (4,1,41,1210,[(5,4),(7,4),(8,38),(9,4)],[(1,33),(5,5)])
  else
    bif i.blt 444 then
      bif i.blt 442 then
        bif i.blt 441 then
          (4,1,47,1066,[(5,1),(7,16),(8,34),(9,256)],[(1,5),(5,477)])
        else
          (1,1,71,2064,[(5,8),(7,32),(8,68),(9,32)],[(1,8),(2,478)])
      else
        bif i.blt 443 then
          (11,1,0,2624,[(5,8),(7,2),(8,17),(9,64)],[(1,8),(2,8),(3,8),(4,9),(6,8),(12,479)])
        else
          (11,17,0,2596,[(5,16),(7,8),(8,1),(9,16),(11,2046)],[(1,8),(2,8),(4,480),(7,7),(14,7),(28,7)])
    else
      bif i.blt 446 then
        bif i.blt 445 then
          (1,3,0,2612,[(5,2),(7,8),(8,1),(9,8)],[(1,8),(2,8),(4,481)])
        else
          (1,5,76,1060,[(5,1),(7,4),(8,68),(9,16)],[(1,8),(2,482),(3,8),(6,9)])
      else
        bif i.blt 447 then
          (1,2,70,2088,[(5,1),(7,1),(8,17),(9,128)],[(1,483),(3,9)])
        else
          (1,12,81,2548,[(5,1),(7,64),(8,17),(9,1)],[(1,484),(13,485)])

private def table448 (i : Nat) : JumpBox :=
  bif i.blt 456 then
    bif i.blt 452 then
      bif i.blt 450 then
        bif i.blt 449 then
          (17,4,0,2600,[(5,8),(7,1),(8,16),(9,256),(11,2031)],[(1,7),(3,7),(7,486),(21,9)])
        else
          (3,4,7,2616,[(5,1),(7,1),(8,16),(9,128)],[(1,7),(7,487)])
      else
        bif i.blt 451 then
          (5,2,75,1084,[(5,4),(7,16),(8,17),(9,64)],[(1,488),(7,7)])
        else
          (2,1,59,2122,[(5,2),(7,2),(8,34),(9,256)],[(1,489),(3,9)])
    else
      bif i.blt 454 then
        bif i.blt 453 then
          (12,1,70,2582,[(5,2),(7,1),(8,34),(9,2)],[(1,490),(13,491)])
        else
          (12,13,64,2462,[(5,8),(7,32),(8,34),(9,16)],[(1,492),(5,5),(25,5)])
      else
        bif i.blt 455 then
          (4,7,21,2574,[(5,1),(7,1),(8,8),(9,64),(11,2046)],[(1,493),(11,11)])
        else
          (4,7,56,2590,[(5,4),(7,1),(8,8),(9,32)],[(1,494),(11,495)])
  else
    bif i.blt 460 then
      bif i.blt 458 then
        bif i.blt 457 then
          (2,1,64,1118,[(5,8),(7,32),(8,34),(9,128)],[(1,496),(3,9)])
        else
          (1,1,48,2156,[(5,4),(7,4),(8,68),(9,1)],[(1,8),(2,497)])
      else
        bif i.blt 459 then
          (1,1,59,2352,[(5,4),(7,2),(8,68),(9,4)],[(1,8),(2,498)])
        else
          (1,13,53,2496,[(5,16),(7,64),(8,68),(9,32)],[(1,8),(2,499),(7,7),(14,7)])
    else
      bif i.blt 462 then
        bif i.blt 461 then
          (13,1,53,2496,[(5,16),(7,64),(8,68),(9,32)],[(1,8),(2,500),(7,7),(14,7)])
        else
          (7,1,10,2608,[(5,2),(7,2),(8,16),(9,128)],[(1,8),(2,8),(4,501),(8,8)])
      else
        bif i.blt 463 then
          (7,1,45,2228,[(5,8),(7,2),(8,16),(9,64)],[(1,8),(2,8),(4,502),(8,8)])
        else
          (7,11,82,2524,[(5,8),(7,16),(8,68),(9,128)],[(1,8),(2,503),(3,8),(6,9),(9,8),(18,9)])

private def table464 (i : Nat) : JumpBox :=
  bif i.blt 472 then
    bif i.blt 468 then
      bif i.blt 466 then
        bif i.blt 465 then
          (1,1,53,1152,[(5,16),(7,64),(8,68),(9,256)],[(1,8),(2,432)])
        else
          (1,2,47,2180,[(5,16),(7,16),(8,17),(9,4)],[(1,504),(3,9)])
      else
        bif i.blt 467 then
          (1,2,58,2376,[(5,16),(7,8),(8,17),(9,16)],[(1,505),(3,9)])
        else
          (13,2,52,2520,[(5,2),(7,2),(8,17),(9,128)],[(1,506),(3,9),(5,5),(15,5)])
    else
      bif i.blt 470 then
        bif i.blt 469 then
          (1,2,52,2520,[(5,2),(7,2),(8,17),(9,128)],[(1,506),(3,9)])
        else
          (1,4,29,2612,[(5,1),(7,32),(8,17),(9,4)],[(1,5),(5,507)])
      else
        bif i.blt 471 then
          (1,4,64,2232,[(5,4),(7,32),(8,17),(9,2)],[(1,508),(5,5)])
        else
          (11,2,81,2548,[(5,1),(7,64),(8,17),(9,1)],[(1,509),(13,510)])
  else
    bif i.blt 476 then
      bif i.blt 474 then
        bif i.blt 473 then
          (2,1,36,2214,[(5,1),(7,32),(8,34),(9,8)],[(1,9),(3,511)])
        else
          (2,1,47,2410,[(5,1),(7,16),(8,34),(9,32)],[(1,512),(3,9)])
      else
        bif i.blt 475 then
          (2,1,41,2554,[(5,4),(7,4),(8,34),(9,256)],[(1,513),(3,9)])
        else
          (4,5,58,2606,[(5,1),(7,8),(8,34),(9,128)],[(1,514),(3,9),(9,9)])
    else
      bif i.blt 478 then
        bif i.blt 477 then
          (4,1,53,2266,[(5,8),(7,64),(8,34),(9,4)],[(1,515),(5,5)])
        else
          (2,1,70,2318,[(5,2),(7,1),(8,34),(9,2)],[(1,490),(3,9)])
      else
        bif i.blt 479 then
          (2,13,64,2462,[(5,8),(7,32),(8,34),(9,16)],[(1,492),(3,9),(5,5),(15,5)])
        else
          (1,3,45,2228,[(5,8),(7,2),(8,17),(9,64)],[(1,8),(2,8),(4,516)])

private def table480 (i : Nat) : JumpBox :=
  bif i.blt 488 then
    bif i.blt 484 then
      bif i.blt 482 then
        bif i.blt 481 then
          (1,1,36,2444,[(5,2),(7,32),(8,68),(9,64)],[(1,8),(2,517)])
        else
          (1,1,30,2588,[(5,8),(7,8),(8,68),(9,1)],[(1,8),(2,518)])
      else
        bif i.blt 483 then
          (5,1,47,2640,[(5,2),(7,16),(8,68),(9,256)],[(1,8),(2,519),(3,8),(6,9)])
        else
          (1,1,42,2300,[(5,16),(7,1),(8,68),(9,8)],[(1,8),(2,520)])
    else
      bif i.blt 486 then
        bif i.blt 485 then
          (3,4,64,2232,[(5,4),(7,32),(8,17),(9,2)],[(1,508),(7,7)])
        else
          (1,2,35,2468,[(5,8),(7,1),(8,17),(9,256)],[(1,521),(3,9)])
      else
        bif i.blt 487 then
          (1,2,29,2612,[(5,1),(7,32),(8,17),(9,4)],[(1,522),(3,9)])
        else
          (1,2,46,2664,[(5,8),(7,64),(8,17),(9,2)],[(1,523),(3,9)])
  else
    bif i.blt 492 then
      bif i.blt 490 then
        bif i.blt 489 then
          (1,2,41,2324,[(5,2),(7,4),(8,17),(9,32)],[(1,524),(3,9)])
        else
          (2,1,24,2502,[(5,16),(7,2),(8,34),(9,1)],[(1,9),(3,525)])
      else
        bif i.blt 491 then
          (2,1,18,2646,[(5,2),(7,64),(8,34),(9,8)],[(1,9),(3,526)])
        else
          (2,1,35,2698,[(5,16),(7,1),(8,34),(9,4)],[(1,527),(3,9)])
    else
      bif i.blt 494 then
        bif i.blt 493 then
          (2,1,30,2358,[(5,4),(7,8),(8,34),(9,64)],[(1,9),(3,528)])
        else
          (1,3,33,2516,[(5,4),(7,16),(8,17),(9,8)],[(1,8),(2,8),(4,529)])
      else
        bif i.blt 495 then
          (1,3,27,2660,[(5,16),(7,4),(8,17),(9,64)],[(1,8),(2,8),(4,530)])
        else
          (1,1,24,2732,[(5,1),(7,2),(8,68),(9,8)],[(1,8),(2,531)])

private def table496 (i : Nat) : JumpBox :=
  bif i.blt 504 then
    bif i.blt 500 then
      bif i.blt 498 then
        bif i.blt 497 then
          (1,3,39,2372,[(5,1),(7,64),(8,17),(9,1)],[(1,8),(2,8),(4,532)])
        else
          (3,4,52,2520,[(5,2),(7,2),(8,17),(9,128)],[(1,533),(7,7)])
      else
        bif i.blt 499 then
          (3,4,46,2664,[(5,8),(7,64),(8,17),(9,2)],[(1,534),(7,7)])
        else
          (1,2,23,2756,[(5,4),(7,8),(8,17),(9,32)],[(1,535),(3,9)])
    else
      bif i.blt 502 then
        bif i.blt 501 then
          (3,4,58,2376,[(5,16),(7,8),(8,17),(9,16)],[(1,536),(7,7)])
        else
          (4,1,41,2554,[(5,4),(7,4),(8,34),(9,256)],[(1,513),(5,5)])
      else
        bif i.blt 503 then
          (4,1,35,2698,[(5,16),(7,1),(8,34),(9,4)],[(1,527),(5,5)])
        else
          (2,1,12,2790,[(5,8),(7,16),(8,34),(9,64)],[(1,9),(3,537)])
  else
    bif i.blt 508 then
      bif i.blt 506 then
        bif i.blt 505 then
          (4,1,47,2410,[(5,1),(7,16),(8,34),(9,32)],[(1,5),(5,538)])
        else
          (1,3,21,2804,[(5,2),(7,1),(8,17),(9,1)],[(1,8),(2,8),(4,539)])
      else
        bif i.blt 507 then
          (1,5,76,2404,[(5,1),(7,4),(8,68),(9,2)],[(1,8),(2,540),(3,8),(6,9)])
        else
          (3,4,40,2808,[(5,1),(7,16),(8,17),(9,16)],[(1,541),(7,7)])
    else
      bif i.blt 510 then
        bif i.blt 509 then
          (5,2,75,2428,[(5,4),(7,16),(8,17),(9,8)],[(1,542),(7,7)])
        else
          (4,1,29,2842,[(5,2),(7,32),(8,34),(9,32)],[(1,543),(5,5)])
      else
        bif i.blt 511 then
          (2,1,64,2462,[(5,8),(7,32),(8,34),(9,16)],[(1,544),(3,9)])
        else
          (1,1,18,2876,[(5,4),(7,64),(8,68),(9,64)],[(1,8),(2,545)])

private def table512 (i : Nat) : JumpBox :=
  bif i.blt 520 then
    bif i.blt 516 then
      bif i.blt 514 then
        bif i.blt 513 then
          (1,1,53,2496,[(5,16),(7,64),(8,68),(9,32)],[(1,8),(2,500)])
        else
          (1,2,17,2900,[(5,16),(7,2),(8,17),(9,256)],[(1,546),(3,9)])
      else
        bif i.blt 515 then
          (2,1,6,2934,[(5,1),(7,4),(8,34),(9,1)],[(1,9),(3,547)])
        else
          (1,3,15,2948,[(5,8),(7,32),(8,17),(9,8)],[(1,8),(2,8),(4,548)])
    else
      bif i.blt 518 then
        bif i.blt 517 then
          (3,4,34,2952,[(5,4),(7,4),(8,17),(9,128)],[(1,549),(7,7)])
        else
          (4,1,23,2986,[(5,8),(7,8),(8,34),(9,256)],[(1,550),(5,5)])
      else
        bif i.blt 519 then
          (1,1,12,3020,[(5,16),(7,16),(8,68),(9,1)],[(1,8),(2,551)])
        else
          (1,2,11,3044,[(5,2),(7,64),(8,17),(9,4)],[(1,552),(3,9)])
  else
    bif i.blt 524 then
      bif i.blt 522 then
        bif i.blt 521 then
          (2,1,0,3078,[(5,4),(7,1),(8,34),(9,8)],[(1,9),(3,553)])
        else
          (1,3,0,3092,[(5,1),(7,8),(8,17),(9,64)],[(1,8),(2,8),(4,554)])
      else
        bif i.blt 523 then
          (3,4,7,3096,[(5,16),(7,1),(8,17),(9,2)],[(1,7),(7,555)])
        else
          (4,7,56,3070,[(5,2),(7,1),(8,136),(9,256)],[(1,556),(11,557)])
    else
      bif i.blt 526 then
        bif i.blt 525 then
          (7,1,45,3104,[(5,4),(7,2),(8,17),(9,1)],[(1,8),(2,8),(4,558),(8,559)])
        else
          (7,11,82,1816,[(5,4),(7,16),(8,68),(9,2)],[(1,8),(2,560),(3,8),(6,9),(9,8),(18,9)])
      else
        bif i.blt 527 then
          (1,4,64,1524,[(5,2),(7,32),(8,17),(9,16)],[(1,561),(5,5)])
        else
          (1,8,11,3068,[(5,1),(7,4),(8,1),(9,256)],[(1,562),(3,9),(9,9)])

private def table528 (i : Nat) : JumpBox :=
  bif i.blt 536 then
    bif i.blt 532 then
      bif i.blt 530 then
        bif i.blt 529 then
          (11,2,81,1840,[(5,16),(7,64),(8,17),(9,8)],[(1,563),(13,564)])
        else
          (4,1,53,1558,[(5,4),(7,64),(8,34),(9,32)],[(1,565),(5,5)])
      else
        bif i.blt 531 then
          (8,1,0,3102,[(5,2),(7,8),(8,2),(9,1)],[(1,9),(3,9),(9,566)])
        else
          (2,1,70,1610,[(5,1),(7,1),(8,34),(9,16)],[(1,567),(3,9)])
    else
      bif i.blt 534 then
        bif i.blt 533 then
          (2,13,64,1754,[(5,4),(7,32),(8,34),(9,128)],[(1,568),(3,9),(5,5),(15,5)])
        else
          (1,1,42,1592,[(5,8),(7,1),(8,68),(9,64)],[(1,8),(2,569)])
      else
        bif i.blt 535 then
          (1,9,0,3056,[(5,1),(7,32),(8,4),(9,1)],[(1,5),(2,5),(5,8),(10,570)])
        else
          (1,1,59,1644,[(5,2),(7,2),(8,68),(9,32)],[(1,8),(2,571)])
  else
    bif i.blt 540 then
      bif i.blt 538 then
        bif i.blt 537 then
          (13,1,53,1788,[(5,8),(7,64),(8,68),(9,256)],[(1,8),(2,572),(7,7),(14,7)])
        else
          (1,2,41,1616,[(5,1),(7,4),(8,17),(9,256)],[(1,573),(3,9)])
      else
        bif i.blt 539 then
          (9,10,52,3000,[(5,1),(7,2),(8,16),(9,2)],[(1,574),(19,575)])
        else
          (1,2,58,1668,[(5,8),(7,8),(8,17),(9,128)],[(1,576),(3,9)])
    else
      bif i.blt 542 then
        bif i.blt 541 then
          (1,2,52,1812,[(5,1),(7,2),(8,17),(9,2)],[(1,577),(3,9)])
        else
          (2,1,30,1650,[(5,2),(7,8),(8,34),(9,1)],[(1,9),(3,578)])
      else
        bif i.blt 543 then
          (10,1,41,1846,[(5,2),(7,4),(8,32),(9,4)],[(1,579),(11,580)])
        else
          (10,19,11,2854,[(5,16),(7,64),(8,128),(9,4)],[(1,581),(29,582)])

private def table544 (i : Nat) : JumpBox :=
  bif i.blt 552 then
    bif i.blt 548 then
      bif i.blt 546 then
        bif i.blt 545 then
          (2,1,47,1702,[(5,16),(7,16),(8,34),(9,256)],[(1,583),(3,9)])
        else
          (2,1,41,1846,[(5,2),(7,4),(8,34),(9,4)],[(1,579),(3,9)])
      else
        bif i.blt 547 then
          (1,3,39,1664,[(5,16),(7,64),(8,17),(9,8)],[(1,8),(2,8),(4,584)])
        else
          (1,1,30,1880,[(5,4),(7,8),(8,68),(9,8)],[(1,8),(2,585)])
    else
      bif i.blt 550 then
        bif i.blt 549 then
          (1,11,10,1780,[(5,4),(7,64),(8,1),(9,16),(11,2045)],[(1,8),(2,8),(3,8),(4,586),(6,8),(12,9)])
        else
          (19,1,0,2888,[(5,1),(7,1),(8,1),(9,8)],[(1,5),(2,5),(4,5),(5,8),(10,8),(20,587)])
      else
        bif i.blt 551 then
          (19,29,31,1684,[(5,8),(7,1),(8,16),(9,16)],[(1,8),(2,8),(3,8),(4,588),(6,8),(8,8),(12,9),(16,8),(24,8),(48,8)])
        else
          (1,1,36,1736,[(5,1),(7,32),(8,68),(9,1)],[(1,8),(2,589)])
  else
    bif i.blt 556 then
      bif i.blt 554 then
        bif i.blt 553 then
          (3,4,58,1668,[(5,8),(7,8),(8,17),(9,128)],[(1,590),(7,7)])
        else
          (1,2,29,1904,[(5,16),(7,32),(8,17),(9,32)],[(1,591),(3,9)])
      else
        bif i.blt 555 then
          (11,4,29,1784,[(5,2),(7,8),(8,16),(9,256),(11,2015)],[(1,592),(3,9),(5,5),(15,5)])
        else
          (1,20,11,2732,[(5,1),(7,64),(8,16),(9,32)],[(1,593),(3,9),(7,7),(21,7)])
    else
      bif i.blt 558 then
        bif i.blt 557 then
          (29,4,50,1688,[(5,4),(7,16),(8,17),(9,256)],[(1,594),(3,9),(11,595),(33,9)])
        else
          (1,2,35,1760,[(5,4),(7,1),(8,17),(9,4)],[(1,596),(3,9)])
      else
        bif i.blt 559 then
          (4,1,47,1702,[(5,16),(7,16),(8,34),(9,256)],[(1,583),(5,5)])
        else
          (2,1,18,1938,[(5,1),(7,64),(8,34),(9,64)],[(1,9),(3,597)])

private def table560 (i : Nat) : JumpBox :=
  bif i.blt 568 then
    bif i.blt 564 then
      bif i.blt 562 then
        bif i.blt 561 then
          (4,1,18,1818,[(5,4),(7,16),(8,32),(9,1),(11,1983)],[(1,598),(5,5)])
        else
          (20,1,0,2766,[(5,2),(7,1),(8,32),(9,64)],[(1,7),(3,7),(7,9),(21,599)])
      else
        bif i.blt 563 then
          (4,1,39,1590,[(5,8),(7,32),(8,34),(9,1)],[(1,600),(5,5)])
        else
          (4,11,76,1622,[(5,8),(7,2),(8,136),(9,2)],[(1,601),(3,9),(5,5),(15,5)])
    else
      bif i.blt 566 then
        bif i.blt 565 then
          (2,1,24,1794,[(5,8),(7,2),(8,34),(9,8)],[(1,9),(3,602)])
        else
          (1,3,27,1952,[(5,8),(7,4),(8,17),(9,1)],[(1,8),(2,8),(4,603)])
      else
        bif i.blt 567 then
          (1,1,7,1852,[(5,8),(7,32),(8,64),(9,2),(11,1919)],[(1,8),(2,604)])
        else
          (1,21,45,2600,[(5,4),(7,1),(8,4),(9,1)],[(1,8),(2,605),(11,8),(22,606)])
  else
    bif i.blt 572 then
      bif i.blt 570 then
        bif i.blt 569 then
          (1,1,28,1624,[(5,16),(7,64),(8,68),(9,2)],[(1,8),(2,607)])
        else
          (11,1,65,1656,[(5,16),(7,4),(8,17),(9,4)],[(1,8),(2,8),(3,8),(4,608),(6,8),(12,9)])
      else
        bif i.blt 571 then
          (1,3,33,1808,[(5,2),(7,16),(8,17),(9,64)],[(1,8),(2,8),(4,609)])
        else
          (3,4,46,1956,[(5,4),(7,64),(8,17),(9,16)],[(1,610),(7,7)])
    else
      bif i.blt 574 then
        bif i.blt 573 then
          (1,2,6,1876,[(5,1),(7,1),(8,1),(9,8),(11,1535)],[(1,9),(3,611)])
        else
          (21,2,44,2096,[(5,16),(7,4),(8,16),(9,4)],[(1,612),(23,613)])
      else
        bif i.blt 575 then
          (21,22,55,2424,[(5,16),(7,2),(8,1),(9,16),(11,1)],[(1,614),(43,615)])
        else
          (1,2,27,1648,[(5,2),(7,2),(8,17),(9,8)],[(1,9),(3,616)])

private def table576 (i : Nat) : JumpBox :=
  bif i.blt 584 then
    bif i.blt 580 then
      bif i.blt 578 then
        bif i.blt 577 then
          (1,4,84,1660,[(5,8),(7,64),(8,17),(9,64)],[(1,617),(5,5)])
        else
          (3,4,52,1812,[(5,1),(7,2),(8,17),(9,2)],[(1,618),(7,7)])
      else
        bif i.blt 579 then
          (4,1,35,1990,[(5,8),(7,1),(8,34),(9,32)],[(1,619),(5,5)])
        else
          (2,3,15,1890,[(5,8),(7,8),(8,8),(9,64),(11,2045)],[(1,620),(5,5)])
    else
      bif i.blt 582 then
        bif i.blt 581 then
          (2,1,33,1734,[(5,1),(7,8),(8,34),(9,8)],[(1,9),(3,621)])
        else
          (2,23,64,1910,[(5,4),(7,16),(8,8),(9,128)],[(1,622),(5,5),(25,5)])
      else
        bif i.blt 583 then
          (22,1,44,2458,[(5,1),(7,4),(8,2),(9,32),(11,1731)],[(1,623),(23,624)])
        else
          (22,43,11,362,[(5,4),(7,4),(8,8),(9,4),(11,1024)],[(1,625),(5,5),(13,626),(65,5)])
  else
    bif i.blt 588 then
      bif i.blt 586 then
        bif i.blt 585 then
          (2,3,36,1662,[(5,16),(7,16),(8,136),(9,64)],[(1,627),(5,5)])
        else
          (4,1,73,1694,[(5,16),(7,1),(8,34),(9,128)],[(1,628),(5,5)])
      else
        bif i.blt 587 then
          (4,1,41,1846,[(5,2),(7,4),(8,34),(9,4)],[(1,579),(5,5)])
        else
          (1,1,24,2024,[(5,16),(7,2),(8,68),(9,64)],[(1,8),(2,629)])
    else
      bif i.blt 590 then
        bif i.blt 589 then
          (3,1,4,1924,[(5,16),(7,16),(8,16),(9,128),(11,2043)],[(1,8),(2,8),(4,630)])
        else
          (1,3,42,1748,[(5,8),(7,64),(8,17),(9,64)],[(1,8),(2,8),(4,631)])
      else
        bif i.blt 591 then
          (23,1,53,1944,[(5,8),(7,32),(8,16),(9,256)],[(1,8),(2,8),(3,8),(4,632),(6,8),(8,8),(12,9),(24,8)])
        else
          (1,1,33,1964,[(5,2),(7,8),(8,68),(9,64)],[(1,8),(2,633)])

private def table592 (i : Nat) : JumpBox :=
  bif i.blt 600 then
    bif i.blt 596 then
      bif i.blt 594 then
        bif i.blt 593 then
          (1,23,1,2272,[(5,8),(7,16),(8,1),(9,2),(11,1415),(23,8384511)],[(1,8),(2,8),(3,8),(4,8),(6,8),(8,634),(12,8),(24,9)])
        else
          (43,1,0,396,[(5,8),(7,8),(8,17),(9,8),(11,1)],[(1,8),(2,8),(4,11),(11,8),(22,8),(44,635)])
      else
        bif i.blt 595 then
          (43,13,6,36,[(5,1),(7,2),(8,1),(9,64)],[(1,8),(2,8),(4,8),(7,7),(8,636),(14,7),(28,7),(56,7)])
        else
          (3,1,25,1696,[(5,1),(7,32),(8,17),(9,128)],[(1,8),(2,8),(4,637)])
    else
      bif i.blt 598 then
        bif i.blt 597 then
          (1,1,62,1728,[(5,1),(7,2),(8,68),(9,256)],[(1,8),(2,638)])
        else
          (1,2,23,2048,[(5,2),(7,8),(8,17),(9,256)],[(1,639),(3,9)])
      else
        bif i.blt 599 then
          (1,4,23,1928,[(5,8),(7,2),(8,1),(9,4),(11,1983)],[(1,640),(5,5)])
        else
          (3,4,61,1752,[(5,4),(7,8),(8,17),(9,2)],[(1,641),(7,7)])
  else
    bif i.blt 604 then
      bif i.blt 602 then
        bif i.blt 601 then
          (1,4,72,1948,[(5,4),(7,4),(8,17),(9,8)],[(1,642),(5,5)])
        else
          (1,2,32,1988,[(5,8),(7,32),(8,17),(9,256)],[(1,643),(3,9)])
      else
        bif i.blt 603 then
          (23,8,60,2236,[(5,2),(7,32),(8,1),(9,1),(11,1968),(23,7340031)],[(1,644),(31,645)])
        else
          (1,44,53,0,[(5,4),(7,32),(8,17),(9,4)],[(1,646),(3,9),(5,5),(9,9),(15,5),(45,5)])
    else
      bif i.blt 606 then
        bif i.blt 605 then
          (13,8,65,0,[(5,8),(7,4),(8,17),(9,32)],[(1,647),(3,9),(7,7),(21,7)])
        else
          (1,4,44,1700,[(5,16),(7,4),(8,17),(9,4)],[(1,648),(5,5)])
      else
        bif i.blt 607 then
          (1,2,61,1752,[(5,4),(7,8),(8,17),(9,2)],[(1,649),(3,9)])
        else
          (2,1,12,2082,[(5,4),(7,16),(8,34),(9,1)],[(1,9),(3,650)])

private def table608 (i : Nat) : JumpBox :=
  bif i.blt 616 then
    bif i.blt 612 then
      bif i.blt 610 then
        bif i.blt 609 then
          (4,1,12,1962,[(5,16),(7,4),(8,2),(9,8),(11,1919)],[(1,651),(5,5)])
        else
          (4,1,50,1786,[(5,8),(7,16),(8,34),(9,4)],[(1,652),(5,5)])
      else
        bif i.blt 611 then
          (4,1,61,1982,[(5,8),(7,8),(8,34),(9,16)],[(1,653),(5,5)])
        else
          (2,1,21,2022,[(5,16),(7,64),(8,34),(9,1)],[(1,9),(3,654)])
    else
      bif i.blt 614 then
        bif i.blt 613 then
          (8,1,49,2270,[(5,4),(7,64),(8,34),(9,2)],[(1,655),(3,9),(9,9)])
        else
          (8,31,34,430,[(5,4),(7,2),(8,128),(9,16),(11,492),(23,8388575),(31,1879048191)],[(1,656),(3,9),(13,657),(39,9)])
      else
        bif i.blt 615 then
          (44,1,42,0,[(5,8),(7,64),(8,34),(9,8)],[(1,9),(3,658),(5,5),(9,9),(15,5),(45,5)])
        else
          (8,1,54,0,[(5,16),(7,8),(8,34),(9,64)],[(1,9),(3,659),(9,9)])
  else
    bif i.blt 620 then
      bif i.blt 618 then
        bif i.blt 617 then
          (4,1,33,1734,[(5,1),(7,8),(8,34),(9,8)],[(1,5),(5,660)])
        else
          (2,1,50,1786,[(5,8),(7,16),(8,34),(9,4)],[(1,652),(3,9)])
      else
        bif i.blt 619 then
          (1,3,21,2096,[(5,1),(7,1),(8,17),(9,8)],[(1,8),(2,8),(4,661)])
        else
          (1,1,1,1996,[(5,1),(7,8),(8,4),(9,16),(11,1791)],[(1,8),(2,662)])
    else
      bif i.blt 622 then
        bif i.blt 621 then
          (1,1,39,1820,[(5,16),(7,32),(8,68),(9,8)],[(1,8),(2,663)])
        else
          (1,1,50,2016,[(5,16),(7,16),(8,68),(9,32)],[(1,8),(2,664)])
      else
        bif i.blt 623 then
          (1,3,30,2036,[(5,4),(7,4),(8,17),(9,8)],[(1,8),(2,8),(4,665)])
        else
          (1,1,38,2304,[(5,8),(7,1),(8,68),(9,4)],[(1,8),(2,666)])

private def table624 (i : Nat) : JumpBox :=
  bif i.blt 632 then
    bif i.blt 628 then
      bif i.blt 626 then
        bif i.blt 625 then
          (31,1,23,336,[(5,8),(7,4),(8,1),(9,32),(11,2040),(23,8388543)],[(1,8),(2,8),(4,8),(8,667),(16,668),(32,669)])
        else
          (31,13,17,344,[(5,1),(7,1),(8,16),(9,256),(11,1982),(31,2147482623)],[(1,8),(2,8),(4,670),(11,8),(22,8),(44,11)])
      else
        bif i.blt 627 then
          (1,3,51,0,[(5,2),(7,4),(8,17),(9,64)],[(1,8),(2,8),(4,671)])
        else
          (1,3,63,0,[(5,4),(7,64),(8,17),(9,1)],[(1,8),(2,8),(4,672)])
    else
      bif i.blt 630 then
        bif i.blt 629 then
          (1,5,62,1728,[(5,1),(7,2),(8,68),(9,256)],[(1,8),(2,673),(3,8),(6,9)])
        else
          (3,4,40,2100,[(5,16),(7,16),(8,17),(9,128)],[(1,674),(7,7)])
      else
        bif i.blt 631 then
          (1,2,0,2020,[(5,4),(7,32),(8,16),(9,64),(11,1023)],[(1,9),(3,675)])
        else
          (1,2,38,1844,[(5,2),(7,1),(8,17),(9,32)],[(1,676),(3,9)])
  else
    bif i.blt 636 then
      bif i.blt 634 then
        bif i.blt 633 then
          (1,2,49,2040,[(5,2),(7,64),(8,17),(9,128)],[(1,677),(3,9)])
        else
          (3,4,49,2040,[(5,2),(7,64),(8,17),(9,128)],[(1,678),(7,7)])
      else
        bif i.blt 635 then
          (1,2,37,2328,[(5,1),(7,4),(8,17),(9,16)],[(1,679),(3,9)])
        else
          (1,8,82,0,[(5,2),(7,8),(8,17),(9,16)],[(1,680),(3,9),(9,9)])
    else
      bif i.blt 638 then
        bif i.blt 637 then
          (1,16,99,220,[(5,16),(7,16),(8,1),(9,8),(11,1887),(23,4194303)],[(1,681),(17,682)])
        else
          (1,32,70,0,[(5,1),(7,64),(8,17),(9,2),(11,1022)],[(1,683),(3,9),(11,11),(33,9)])
      else
        bif i.blt 639 then
          (13,4,36,348,[(5,16),(7,16),(8,1),(9,8),(11,1023),(31,2147467263)],[(1,684),(17,685)])
        else
          (3,4,70,0,[(5,1),(7,64),(8,17),(9,2)],[(1,686),(7,7)])

private def table640 (i : Nat) : JumpBox :=
  bif i.blt 648 then
    bif i.blt 644 then
      bif i.blt 642 then
        bif i.blt 641 then
          (3,4,82,0,[(5,2),(7,8),(8,17),(9,16)],[(1,687),(7,7)])
        else
          (5,2,61,1752,[(5,4),(7,8),(8,17),(9,2)],[(1,649),(7,7)])
      else
        bif i.blt 643 then
          (4,1,29,2134,[(5,1),(7,32),(8,34),(9,256)],[(1,5),(5,688)])
        else
          (2,3,0,2034,[(5,1),(7,2),(8,128),(9,1),(11,2043)],[(1,5),(5,689)])
    else
      bif i.blt 646 then
        bif i.blt 645 then
          (2,1,27,1878,[(5,4),(7,2),(8,34),(9,64)],[(1,9),(3,690)])
        else
          (2,1,38,2074,[(5,4),(7,1),(8,34),(9,256)],[(1,691),(3,9)])
      else
        bif i.blt 647 then
          (4,1,38,2074,[(5,4),(7,1),(8,34),(9,256)],[(1,691),(5,5)])
        else
          (2,1,26,2362,[(5,2),(7,8),(8,34),(9,32)],[(1,692),(3,9)])
  else
    bif i.blt 652 then
      bif i.blt 650 then
        bif i.blt 649 then
          (8,1,71,0,[(5,4),(7,16),(8,34),(9,32)],[(1,693),(3,9),(9,9)])
        else
          (16,1,88,142,[(5,1),(7,32),(8,34),(9,16),(23,8388606)],[(1,694),(17,695)])
      else
        bif i.blt 651 then
          (16,17,11,94,[(5,2),(7,1),(8,2),(9,4),(11,2042),(17,131063)],[(1,696),(3,9),(11,11),(33,9)])
        else
          (32,1,59,0,[(5,2),(7,1),(8,34),(9,4),(11,2046)],[(1,697),(3,9),(11,11),(33,9)])
    else
      bif i.blt 654 then
        bif i.blt 653 then
          (4,1,25,22,[(5,1),(7,32),(8,34),(9,16),(11,2046)],[(1,5),(5,698)])
        else
          (4,17,0,222,[(5,2),(7,1),(8,2),(9,4),(31,2147483646)],[(1,7),(3,7),(7,699),(21,9)])
      else
        bif i.blt 655 then
          (4,1,59,0,[(5,2),(7,1),(8,34),(9,4)],[(1,697),(5,5)])
        else
          (4,1,71,0,[(5,4),(7,16),(8,34),(9,32)],[(1,693),(5,5)])

private def table656 (i : Nat) : JumpBox :=
  bif i.blt 664 then
    bif i.blt 660 then
      bif i.blt 658 then
        bif i.blt 657 then
          (1,5,58,2128,[(5,1),(7,8),(8,68),(9,16)],[(1,8),(2,700),(3,8),(6,9)])
        else
          (3,5,0,2028,[(5,1),(7,64),(8,16),(9,32),(11,1919)],[(1,8),(2,8),(4,701),(8,8)])
      else
        bif i.blt 659 then
          (1,3,36,1892,[(5,1),(7,16),(8,17),(9,1)],[(1,8),(2,8),(4,702)])
        else
          (1,1,27,2108,[(5,8),(7,2),(8,68),(9,1)],[(1,8),(2,703)])
    else
      bif i.blt 662 then
        bif i.blt 661 then
          (1,1,15,2396,[(5,4),(7,16),(8,68),(9,64)],[(1,8),(2,704)])
        else
          (1,1,60,0,[(5,8),(7,32),(8,68),(9,64)],[(1,8),(2,705)])
      else
        bif i.blt 663 then
          (1,1,77,0,[(5,2),(7,64),(8,68),(9,32)],[(1,8),(2,706)])
        else
          (1,17,48,16,[(5,4),(7,2),(8,68),(9,8),(23,8257535)],[(1,8),(2,9),(3,8),(6,707),(9,8),(18,9)])
  else
    bif i.blt 668 then
      bif i.blt 666 then
        bif i.blt 665 then
          (17,1,0,128,[(5,4),(7,2),(8,4),(9,8),(11,2039),(17,131055)],[(1,8),(2,9),(3,8),(6,708),(9,8),(18,9)])
        else
          (1,1,48,0,[(5,4),(7,2),(8,68),(9,8)],[(1,8),(2,709)])
      else
        bif i.blt 667 then
          (1,5,54,16,[(5,1),(7,8),(8,68),(9,1),(11,2015)],[(1,8),(2,9),(3,8),(6,710)])
        else
          (17,7,0,196,[(5,8),(7,1),(8,1),(9,1),(31,2147483519)],[(1,8),(2,8),(3,8),(4,8),(6,8),(8,9),(12,8),(24,711)])
    else
      bif i.blt 670 then
        bif i.blt 669 then
          (5,2,57,2152,[(5,4),(7,32),(8,17),(9,64)],[(1,712),(7,7)])
        else
          (5,4,0,2032,[(5,16),(7,8),(8,1),(9,1),(11,2046)],[(1,9),(3,9),(9,713)])
      else
        bif i.blt 671 then
          (3,4,55,1896,[(5,16),(7,2),(8,17),(9,16)],[(1,714),(7,7)])
        else
          (1,2,26,2132,[(5,1),(7,8),(8,17),(9,4)],[(1,715),(3,9)])

private def table672 (i : Nat) : JumpBox :=
  bif i.blt 680 then
    bif i.blt 676 then
      bif i.blt 674 then
        bif i.blt 673 then
          (1,2,14,2420,[(5,16),(7,64),(8,17),(9,256)],[(1,716),(3,9)])
        else
          (1,2,59,0,[(5,1),(7,1),(8,17),(9,256)],[(1,717),(3,9)])
      else
        bif i.blt 675 then
          (1,2,76,0,[(5,8),(7,2),(8,17),(9,128)],[(1,718),(3,9)])
        else
          (17,6,87,0,[(5,8),(7,1),(8,17),(9,1),(23,8388606)],[(1,719),(23,23)])
    else
      bif i.blt 678 then
        bif i.blt 677 then
          (1,6,0,112,[(5,8),(7,1),(8,1),(9,1),(11,1535),(17,130047)],[(1,7),(7,720)])
        else
          (1,2,47,0,[(5,16),(7,8),(8,17),(9,32)],[(1,721),(3,9)])
      else
        bif i.blt 679 then
          (5,6,93,0,[(5,2),(7,4),(8,17),(9,64),(11,2046)],[(1,722),(11,11)])
        else
          (7,24,75,0,[(5,4),(7,8),(8,17),(9,64),(31,2147483646)],[(1,723),(31,31)])
  else
    bif i.blt 684 then
      bif i.blt 682 then
        bif i.blt 681 then
          (2,1,46,2186,[(5,8),(7,64),(8,34),(9,128)],[(1,724),(3,9)])
        else
          (4,9,39,1986,[(5,8),(7,32),(8,2),(9,1),(11,1535)],[(1,725),(13,726)])
      else
        bif i.blt 683 then
          (4,1,44,1930,[(5,1),(7,4),(8,34),(9,32)],[(1,5),(5,727)])
        else
          (2,1,15,2166,[(5,2),(7,16),(8,34),(9,8)],[(1,9),(3,728)])
    else
      bif i.blt 686 then
        bif i.blt 685 then
          (2,1,3,2454,[(5,1),(7,1),(8,34),(9,1)],[(1,9),(3,729)])
        else
          (2,1,48,0,[(5,2),(7,2),(8,34),(9,1)],[(1,9),(3,730)])
      else
        bif i.blt 687 then
          (2,1,65,0,[(5,16),(7,4),(8,34),(9,256)],[(1,731),(3,9)])
        else
          (6,1,76,0,[(5,16),(7,2),(8,34),(9,2)],[(1,732),(7,7)])

private def table688 (i : Nat) : JumpBox :=
  bif i.blt 696 then
    bif i.blt 692 then
      bif i.blt 690 then
        bif i.blt 689 then
          (6,7,11,86,[(5,1),(7,1),(8,128),(9,128),(11,2015),(17,131070)],[(1,733),(13,734)])
        else
          (2,1,36,0,[(5,1),(7,16),(8,34),(9,64)],[(1,9),(3,735)])
      else
        bif i.blt 691 then
          (6,1,82,0,[(5,4),(7,8),(8,34),(9,128)],[(1,736),(7,7)])
        else
          (24,1,64,0,[(5,8),(7,16),(8,34),(9,128)],[(1,737),(5,5),(25,5)])
    else
      bif i.blt 694 then
        bif i.blt 693 then
          (1,1,35,2220,[(5,16),(7,1),(8,68),(9,256)],[(1,8),(2,738)])
        else
          (9,1,28,1624,[(5,16),(7,64),(8,68),(9,2)],[(1,8),(2,607),(5,5),(10,5)])
      else
        bif i.blt 695 then
          (9,13,13,1900,[(5,2),(7,16),(8,64),(9,16),(11,2046),(13,7167)],[(1,8),(2,739),(11,8),(22,11)])
        else
          (1,5,73,1924,[(5,1),(7,1),(8,68),(9,2)],[(1,8),(2,740),(3,8),(6,9)])
  else
    bif i.blt 700 then
      bif i.blt 698 then
        bif i.blt 697 then
          (1,3,24,2180,[(5,16),(7,1),(8,17),(9,64)],[(1,8),(2,8),(4,741)])
        else
          (1,3,12,2468,[(5,8),(7,8),(8,17),(9,8)],[(1,8),(2,8),(4,742)])
      else
        bif i.blt 699 then
          (1,3,57,0,[(5,16),(7,16),(8,17),(9,8)],[(1,8),(2,8),(4,743)])
        else
          (1,1,54,0,[(5,1),(7,8),(8,68),(9,1)],[(1,8),(2,744)])
    else
      bif i.blt 702 then
        bif i.blt 701 then
          (1,1,65,0,[(5,1),(7,4),(8,68),(9,4)],[(1,8),(2,745)])
        else
          (7,1,0,36,[(5,2),(7,2),(8,1),(9,256),(11,1983)],[(1,8),(2,8),(4,8),(8,746)])
      else
        bif i.blt 703 then
          (7,13,56,0,[(5,8),(7,64),(8,17),(9,4),(17,122879)],[(1,8),(2,8),(4,747),(5,5),(10,5),(20,5)])
        else
          (1,3,45,0,[(5,8),(7,1),(8,17),(9,1)],[(1,8),(2,8),(4,748)])

private def table704 (i : Nat) : JumpBox :=
  bif i.blt 712 then
    bif i.blt 708 then
      bif i.blt 706 then
        bif i.blt 705 then
          (1,1,71,0,[(5,8),(7,16),(8,68),(9,256)],[(1,8),(2,749)])
        else
          (1,1,53,0,[(5,16),(7,32),(8,68),(9,256)],[(1,8),(2,750)])
      else
        bif i.blt 707 then
          (1,2,34,2244,[(5,2),(7,4),(8,17),(9,2)],[(1,751),(3,9)])
        else
          (13,2,12,1924,[(5,8),(7,64),(8,1),(9,64),(13,4095)],[(1,9),(3,752),(5,5),(15,5)])
    else
      bif i.blt 710 then
        bif i.blt 709 then
          (5,2,72,1948,[(5,4),(7,4),(8,17),(9,8)],[(1,753),(7,7)])
        else
          (3,4,43,2184,[(5,8),(7,16),(8,17),(9,2)],[(1,754),(7,7)])
      else
        bif i.blt 711 then
          (3,4,31,2472,[(5,4),(7,1),(8,17),(9,128)],[(1,7),(7,755)])
        else
          (3,4,76,0,[(5,8),(7,2),(8,17),(9,128)],[(1,756),(7,7)])
  else
    bif i.blt 716 then
      bif i.blt 714 then
        bif i.blt 713 then
          (1,2,53,0,[(5,4),(7,32),(8,17),(9,4)],[(1,757),(3,9)])
        else
          (1,2,64,0,[(5,4),(7,16),(8,17),(9,16)],[(1,758),(3,9)])
      else
        bif i.blt 715 then
          (1,8,34,0,[(5,16),(7,4),(8,1),(9,128),(11,2039)],[(1,759),(3,9),(9,9)])
        else
          (13,4,75,0,[(5,4),(7,8),(8,17),(9,64),(17,131070)],[(1,760),(17,17)])
    else
      bif i.blt 718 then
        bif i.blt 717 then
          (3,4,64,0,[(5,4),(7,16),(8,17),(9,16)],[(1,761),(7,7)])
        else
          (1,2,70,0,[(5,1),(7,64),(8,17),(9,2)],[(1,762),(3,9)])
      else
        bif i.blt 719 then
          (1,2,52,0,[(5,2),(7,1),(8,17),(9,2)],[(1,763),(3,9)])
        else
          (2,1,23,2278,[(5,4),(7,8),(8,34),(9,4)],[(1,764),(3,9)])

private def table720 (i : Nat) : JumpBox :=
  bif i.blt 728 then
    bif i.blt 724 then
      bif i.blt 722 then
        bif i.blt 721 then
          (2,3,21,1938,[(5,2),(7,4),(8,8),(9,1),(13,8187)],[(1,765),(5,5)])
        else
          (2,1,61,1982,[(5,8),(7,8),(8,34),(9,16)],[(1,653),(3,9)])
      else
        bif i.blt 723 then
          (4,1,32,2218,[(5,16),(7,32),(8,34),(9,4)],[(1,766),(5,5)])
        else
          (4,7,80,2446,[(5,16),(7,1),(8,136),(9,32)],[(1,767),(11,768)])
    else
      bif i.blt 726 then
        bif i.blt 725 then
          (4,1,65,0,[(5,16),(7,4),(8,34),(9,256)],[(1,731),(5,5)])
        else
          (2,1,42,0,[(5,8),(7,64),(8,34),(9,8)],[(1,9),(3,658)])
      else
        bif i.blt 727 then
          (2,1,53,0,[(5,8),(7,32),(8,34),(9,32)],[(1,769),(3,9)])
        else
          (8,1,23,0,[(5,1),(7,8),(8,2),(9,256),(11,2031)],[(1,770),(3,9),(9,9)])
  else
    bif i.blt 732 then
      bif i.blt 730 then
        bif i.blt 729 then
          (4,1,64,0,[(5,8),(7,16),(8,34),(9,128)],[(1,737),(5,5)])
        else
          (4,1,53,0,[(5,8),(7,32),(8,34),(9,32)],[(1,769),(5,5)])
      else
        bif i.blt 731 then
          (2,1,59,0,[(5,2),(7,1),(8,34),(9,4)],[(1,697),(3,9)])
        else
          (2,1,41,0,[(5,4),(7,2),(8,34),(9,4)],[(1,771),(3,9)])
    else
      bif i.blt 734 then
        bif i.blt 733 then
          (1,1,12,2312,[(5,8),(7,16),(8,68),(9,8)],[(1,8),(2,772)])
        else
          (3,1,10,1972,[(5,4),(7,8),(8,16),(9,2),(13,8183)],[(1,8),(2,8),(4,773)])
      else
        bif i.blt 735 then
          (1,1,21,2252,[(5,1),(7,64),(8,68),(9,8)],[(1,8),(2,774)])
        else
          (7,1,69,36,[(5,1),(7,2),(8,17),(9,64)],[(1,8),(2,8),(4,775),(8,776)])

private def table736 (i : Nat) : JumpBox :=
  bif i.blt 744 then
    bif i.blt 740 then
      bif i.blt 738 then
        bif i.blt 737 then
          (7,11,106,2380,[(5,1),(7,16),(8,68),(9,128),(11,767)],[(1,8),(2,777),(3,8),(6,9),(9,8),(18,9)])
        else
          (1,1,42,0,[(5,16),(7,64),(8,68),(9,64)],[(1,8),(2,778)])
      else
        bif i.blt 739 then
          (1,1,12,0,[(5,2),(7,16),(8,4),(9,1),(11,2015)],[(1,8),(2,779)])
        else
          (1,1,30,0,[(5,8),(7,4),(8,68),(9,8)],[(1,8),(2,780)])
    else
      bif i.blt 742 then
        bif i.blt 741 then
          (1,2,11,2336,[(5,1),(7,64),(8,17),(9,32)],[(1,781),(3,9)])
        else
          (1,4,29,1976,[(5,2),(7,1),(8,1),(9,32),(13,8063)],[(1,782),(5,5)])
      else
        bif i.blt 743 then
          (1,2,20,2276,[(5,4),(7,2),(8,17),(9,32)],[(1,783),(3,9)])
        else
          (1,4,88,0,[(5,16),(7,32),(8,17),(9,2)],[(1,784),(5,5)])
  else
    bif i.blt 748 then
      bif i.blt 746 then
        bif i.blt 745 then
          (1,8,65,0,[(5,8),(7,4),(8,17),(9,32)],[(1,647),(3,9),(9,9)])
        else
          (11,2,105,2404,[(5,4),(7,64),(8,17),(9,1),(11,1021)],[(1,785),(13,786)])
      else
        bif i.blt 747 then
          (1,2,41,0,[(5,2),(7,2),(8,17),(9,256)],[(1,787),(3,9)])
        else
          (1,2,11,0,[(5,8),(7,64),(8,16),(9,4),(11,1919)],[(1,788),(3,9)])
    else
      bif i.blt 750 then
        bif i.blt 749 then
          (1,2,29,0,[(5,1),(7,16),(8,17),(9,32)],[(1,789),(3,9)])
        else
          (2,1,0,2370,[(5,2),(7,1),(8,34),(9,64)],[(1,9),(3,790)])
      else
        bif i.blt 751 then
          (4,1,18,2010,[(5,4),(7,2),(8,2),(9,64),(13,7935)],[(1,791),(5,5)])
        else
          (2,1,9,2310,[(5,8),(7,4),(8,34),(9,64)],[(1,9),(3,792)])

private def table752 (i : Nat) : JumpBox :=
  bif i.blt 760 then
    bif i.blt 756 then
      bif i.blt 754 then
        bif i.blt 753 then
          (4,1,77,6,[(5,1),(7,64),(8,34),(9,4)],[(1,5),(5,793)])
        else
          (2,1,94,0,[(5,8),(7,1),(8,34),(9,2)],[(1,794),(3,9)])
      else
        bif i.blt 755 then
          (2,13,0,2318,[(5,1),(7,32),(8,34),(9,16),(11,2037),(13,3079)],[(1,5),(3,5),(5,795),(15,9)])
        else
          (2,1,30,0,[(5,4),(7,4),(8,34),(9,1)],[(1,9),(3,796)])
    else
      bif i.blt 758 then
        bif i.blt 757 then
          (2,1,0,8,[(5,16),(7,1),(8,32),(9,8),(11,1791)],[(1,9),(3,797)])
        else
          (2,1,18,0,[(5,2),(7,32),(8,34),(9,64)],[(1,9),(3,798)])
      else
        bif i.blt 759 then
          (1,3,0,2384,[(5,16),(7,8),(8,17),(9,1)],[(1,8),(2,8),(4,799)])
        else
          (1,1,7,2044,[(5,8),(7,4),(8,4),(9,128),(13,7679)],[(1,8),(2,800)])
  else
    bif i.blt 764 then
      bif i.blt 762 then
        bif i.blt 761 then
          (1,3,18,2324,[(5,2),(7,32),(8,17),(9,1)],[(1,8),(2,8),(4,801)])
        else
          (1,5,106,0,[(5,1),(7,16),(8,68),(9,128)],[(1,8),(2,802),(3,8),(6,9)])
      else
        bif i.blt 763 then
          (1,1,83,0,[(5,16),(7,2),(8,68),(9,4)],[(1,8),(2,803)])
        else
          (13,5,0,2312,[(5,1),(7,8),(8,68),(9,1),(11,1727),(13,236)],[(1,8),(2,9),(3,8),(6,9),(9,8),(18,804)])
    else
      bif i.blt 766 then
        bif i.blt 765 then
          (1,3,39,0,[(5,1),(7,32),(8,17),(9,8)],[(1,8),(2,8),(4,805)])
        else
          (1,3,0,22,[(5,4),(7,8),(8,1),(9,64),(11,2046)],[(1,8),(2,8),(4,806)])
      else
        bif i.blt 767 then
          (1,3,27,0,[(5,16),(7,2),(8,17),(9,1)],[(1,8),(2,8),(4,807)])
        else
          (3,4,0,2388,[(5,8),(7,1),(8,17),(9,16)],[(1,7),(7,808)])

private def table768 (i : Nat) : JumpBox :=
  bif i.blt 776 then
    bif i.blt 772 then
      bif i.blt 770 then
        bif i.blt 769 then
          (1,2,6,2068,[(5,1),(7,16),(8,16),(9,1),(13,6143)],[(1,9),(3,809)])
        else
          (3,4,37,2328,[(5,1),(7,4),(8,17),(9,16)],[(1,810),(7,7)])
      else
        bif i.blt 771 then
          (5,2,105,0,[(5,4),(7,64),(8,17),(9,1)],[(1,785),(7,7)])
        else
          (1,2,82,0,[(5,2),(7,8),(8,17),(9,16)],[(1,811),(3,9)])
    else
      bif i.blt 774 then
        bif i.blt 773 then
          (5,18,87,2176,[(5,8),(7,1),(8,17),(9,1),(11,2027),(13,7552)],[(1,812),(23,813)])
        else
          (3,4,58,0,[(5,16),(7,4),(8,17),(9,128)],[(1,814),(7,7)])
      else
        bif i.blt 775 then
          (3,4,0,26,[(5,2),(7,1),(8,16),(9,2),(11,2031)],[(1,7),(7,815)])
        else
          (3,4,46,0,[(5,8),(7,32),(8,17),(9,16)],[(1,816),(7,7)])
  else
    bif i.blt 780 then
      bif i.blt 778 then
        bif i.blt 777 then
          (4,7,11,2362,[(5,1),(7,1),(8,136),(9,4)],[(1,817),(11,818)])
        else
          (2,3,15,2082,[(5,8),(7,1),(8,128),(9,8),(13,8189)],[(1,819),(5,5)])
      else
        bif i.blt 779 then
          (4,1,26,2362,[(5,2),(7,8),(8,34),(9,32)],[(1,692),(5,5)])
        else
          (2,1,71,0,[(5,4),(7,16),(8,34),(9,32)],[(1,693),(3,9)])
    else
      bif i.blt 782 then
        bif i.blt 781 then
          (18,1,76,1706,[(5,16),(7,2),(8,34),(9,2),(11,2015),(13,7965)],[(1,732),(19,820)])
        else
          (18,23,11,1990,[(5,2),(7,4),(8,136),(9,32),(11,2039),(13,1980)],[(1,821),(41,822)])
      else
        bif i.blt 783 then
          (4,1,47,6,[(5,1),(7,8),(8,34),(9,256)],[(1,5),(5,823)])
        else
          (4,7,38,0,[(5,8),(7,1),(8,8),(9,256),(11,2046)],[(1,824),(11,11)])

private def table784 (i : Nat) : JumpBox :=
  bif i.blt 792 then
    bif i.blt 788 then
      bif i.blt 786 then
        bif i.blt 785 then
          (4,1,35,0,[(5,16),(7,64),(8,34),(9,32)],[(1,825),(5,5)])
        else
          (7,1,0,2396,[(5,2),(7,2),(8,17),(9,8)],[(1,8),(2,8),(4,826),(8,827)])
      else
        bif i.blt 787 then
          (7,11,85,1900,[(5,2),(7,16),(8,68),(9,16)],[(1,8),(2,828),(3,8),(6,9),(9,8),(18,9)])
        else
          (3,1,4,2116,[(5,16),(7,2),(8,1),(9,16),(13,8187)],[(1,8),(2,8),(4,829)])
    else
      bif i.blt 790 then
        bif i.blt 789 then
          (1,19,56,1560,[(5,8),(7,64),(8,17),(9,4),(11,2043),(13,1918),(19,524263)],[(1,8),(2,8),(4,830),(5,5),(10,5),(20,5)])
        else
          (23,1,0,196,[(5,4),(7,8),(8,17),(9,64),(13,8188)],[(1,8),(2,8),(3,8),(4,9),(6,8),(8,9),(12,831),(24,832)])
      else
        bif i.blt 791 then
          (23,41,10,1624,[(5,4),(7,2),(8,17),(9,2),(11,2046),(13,7926)],[(1,8),(2,8),(4,833),(8,834),(16,835),(32,836),(64,837)])
        else
          (1,5,76,0,[(5,1),(7,2),(8,68),(9,16)],[(1,8),(2,838),(3,8),(6,9)])
  else
    bif i.blt 796 then
      bif i.blt 794 then
        bif i.blt 793 then
          (7,1,27,0,[(5,16),(7,2),(8,16),(9,1)],[(1,8),(2,8),(4,839),(8,8)])
        else
          (1,1,24,0,[(5,1),(7,1),(8,68),(9,64)],[(1,8),(2,840)])
      else
        bif i.blt 795 then
          (1,4,0,2400,[(5,1),(7,32),(8,1),(9,128)],[(1,5),(5,841)])
        else
          (1,8,44,1700,[(5,16),(7,4),(8,17),(9,4)],[(1,842),(3,9),(9,9)])
    else
      bif i.blt 798 then
        bif i.blt 797 then
          (11,2,84,1924,[(5,8),(7,64),(8,17),(9,64)],[(1,843),(13,844)])
        else
          (1,4,23,2120,[(5,8),(7,32),(8,16),(9,256),(13,8127)],[(1,845),(5,5)])
      else
        bif i.blt 799 then
          (19,4,75,1564,[(5,4),(7,8),(8,17),(9,64),(11,1983),(13,6115),(19,523903)],[(1,760),(23,846)])
        else
          (1,12,69,0,[(5,16),(7,2),(8,17),(9,1),(13,4094)],[(1,847),(13,13)])

private def table800 (i : Nat) : JumpBox :=
  bif i.blt 808 then
    bif i.blt 804 then
      bif i.blt 802 then
        bif i.blt 801 then
          (1,24,63,0,[(5,2),(7,64),(8,17),(9,8)],[(1,848),(5,5),(25,5)])
        else
          (41,4,29,0,[(5,2),(7,32),(8,17),(9,32),(13,8063)],[(1,849),(3,9),(5,5),(9,9),(15,5),(45,5)])
      else
        bif i.blt 803 then
          (41,8,69,0,[(5,1),(7,4),(8,17),(9,1)],[(1,850),(7,7),(49,7)])
        else
          (41,16,23,240,[(5,8),(7,8),(8,17),(9,256),(13,8127)],[(1,851),(3,9),(19,852),(57,9)])
    else
      bif i.blt 806 then
        bif i.blt 805 then
          (41,32,57,1348,[(5,16),(7,32),(8,17),(9,64),(11,1023)],[(1,853),(73,854)])
        else
          (41,64,29,0,[(5,2),(7,4),(8,1),(9,4),(13,3967)],[(1,855),(3,9),(5,5),(7,7),(15,5),(21,7),(35,5),(105,5)])
      else
        bif i.blt 807 then
          (5,2,75,0,[(5,4),(7,8),(8,17),(9,64)],[(1,856),(7,7)])
        else
          (1,4,46,0,[(5,8),(7,32),(8,17),(9,16)],[(1,816),(5,5)])
  else
    bif i.blt 812 then
      bif i.blt 810 then
        bif i.blt 809 then
          (1,2,23,0,[(5,4),(7,4),(8,17),(9,256)],[(1,857),(3,9)])
        else
          (4,5,0,2394,[(5,1),(7,8),(8,32),(9,8)],[(1,9),(3,858),(9,9)])
      else
        bif i.blt 811 then
          (8,1,33,1734,[(5,1),(7,8),(8,34),(9,8)],[(1,9),(3,621),(9,9)])
        else
          (2,1,73,1694,[(5,16),(7,1),(8,34),(9,128)],[(1,628),(3,9)])
    else
      bif i.blt 814 then
        bif i.blt 813 then
          (2,13,67,1838,[(5,2),(7,32),(8,34),(9,2)],[(1,859),(3,9),(5,5),(15,5)])
        else
          (4,1,12,2154,[(5,16),(7,64),(8,32),(9,1),(13,8063)],[(1,860),(5,5)])
      else
        bif i.blt 815 then
          (4,23,11,1378,[(5,1),(7,32),(8,136),(9,4),(11,1919),(13,3836),(19,518143)],[(1,861),(3,9),(9,9),(27,9)])
        else
          (12,1,58,0,[(5,1),(7,4),(8,34),(9,2),(13,8190)],[(1,862),(13,13)])

private def table816 (i : Nat) : JumpBox :=
  bif i.blt 824 then
    bif i.blt 820 then
      bif i.blt 818 then
        bif i.blt 817 then
          (24,1,52,0,[(5,4),(7,1),(8,34),(9,16)],[(1,863),(5,5),(25,5)])
        else
          (4,1,18,0,[(5,4),(7,64),(8,34),(9,64),(13,7935)],[(1,864),(5,5)])
      else
        bif i.blt 819 then
          (8,1,58,0,[(5,2),(7,8),(8,34),(9,2)],[(1,865),(3,9),(9,9)])
        else
          (16,1,12,274,[(5,16),(7,16),(8,34),(9,1),(13,8063)],[(1,866),(17,867)])
    else
      bif i.blt 822 then
        bif i.blt 821 then
          (16,19,45,0,[(5,4),(7,2),(8,136),(9,1)],[(1,868),(5,5),(7,7),(35,5)])
        else
          (32,1,46,0,[(5,1),(7,64),(8,34),(9,128),(11,2046)],[(1,869),(3,9),(11,11),(33,9)])
      else
        bif i.blt 823 then
          (32,73,52,662,[(5,4),(7,2),(8,34),(9,128)],[(1,870),(3,9),(5,5),(7,7),(15,5),(21,7),(35,5),(105,5)])
        else
          (64,1,18,0,[(5,4),(7,8),(8,2),(9,8),(13,7934)],[(1,871),(5,5),(13,13),(65,5)])
  else
    bif i.blt 828 then
      bif i.blt 826 then
        bif i.blt 825 then
          (2,1,64,0,[(5,8),(7,16),(8,34),(9,128)],[(1,737),(3,9)])
        else
          (2,1,12,0,[(5,8),(7,8),(8,34),(9,1)],[(1,9),(3,872)])
      else
        bif i.blt 827 then
          (5,3,0,2408,[(5,8),(7,64),(8,1),(9,64)],[(1,8),(2,8),(4,8),(8,873)])
        else
          (13,1,56,1872,[(5,4),(7,64),(8,68),(9,4)],[(1,8),(2,874),(7,7),(14,7)])
    else
      bif i.blt 830 then
        bif i.blt 829 then
          (1,1,1,2188,[(5,1),(7,1),(8,64),(9,2),(13,7935)],[(1,8),(2,875)])
        else
          (23,1,0,1412,[(5,2),(7,64),(8,17),(9,8),(11,1791),(13,7672),(19,511999)],[(1,8),(2,8),(3,8),(4,9),(6,8),(8,9),(12,876),(24,877)])
      else
        bif i.blt 831 then
          (1,1,47,0,[(5,2),(7,8),(8,68),(9,4)],[(1,8),(2,878)])
        else
          (1,1,41,0,[(5,8),(7,2),(8,68),(9,32)],[(1,8),(2,879)])

private def table832 (i : Nat) : JumpBox :=
  bif i.blt 840 then
    bif i.blt 836 then
      bif i.blt 834 then
        bif i.blt 833 then
          (1,1,7,0,[(5,8),(7,1),(8,68),(9,128),(13,7679)],[(1,8),(2,880)])
        else
          (1,1,47,0,[(5,4),(7,16),(8,68),(9,4)],[(1,8),(2,881)])
      else
        bif i.blt 835 then
          (1,1,1,14,[(5,1),(7,32),(8,68),(9,2),(13,7935)],[(1,8),(2,882)])
        else
          (1,17,35,148,[(5,2),(7,1),(8,68),(9,256),(13,6143)],[(1,8),(2,883),(3,8),(6,9),(9,8),(18,9)])
    else
      bif i.blt 838 then
        bif i.blt 837 then
          (19,1,34,0,[(5,8),(7,4),(8,17),(9,2)],[(1,8),(2,8),(4,884),(5,5),(10,5),(20,5)])
        else
          (1,1,35,0,[(5,2),(7,1),(8,68),(9,256)],[(1,8),(2,885)])
      else
        bif i.blt 839 then
          (73,1,41,696,[(5,8),(7,4),(8,68),(9,256)],[(1,8),(2,886),(37,8),(74,887)])
        else
          (1,1,7,0,[(5,8),(7,16),(8,4),(9,16),(13,7679)],[(1,8),(2,888)])
  else
    bif i.blt 844 then
      bif i.blt 842 then
        bif i.blt 841 then
          (1,3,21,0,[(5,2),(7,64),(8,17),(9,8)],[(1,8),(2,8),(4,889)])
        else
          (3,8,38,2372,[(5,2),(7,1),(8,17),(9,32)],[(1,890),(11,891)])
      else
        bif i.blt 843 then
          (1,2,55,1896,[(5,16),(7,2),(8,17),(9,16)],[(1,892),(3,9)])
        else
          (1,2,0,2212,[(5,4),(7,4),(8,1),(9,8),(13,7167)],[(1,9),(3,893)])
    else
      bif i.blt 846 then
        bif i.blt 845 then
          (1,12,57,0,[(5,8),(7,16),(8,17),(9,64),(13,4094)],[(1,894),(13,13)])
        else
          (1,24,0,1216,[(5,1),(7,4),(8,1),(9,1),(11,1023),(13,3966),(19,131071)],[(1,5),(5,895),(25,896)])
      else
        bif i.blt 847 then
          (1,2,46,0,[(5,8),(7,32),(8,17),(9,16)],[(1,897),(3,9)])
        else
          (1,2,40,0,[(5,1),(7,8),(8,17),(9,128)],[(1,898),(3,9)])

private def table848 (i : Nat) : JumpBox :=
  bif i.blt 856 then
    bif i.blt 852 then
      bif i.blt 850 then
        bif i.blt 849 then
          (1,2,6,0,[(5,1),(7,4),(8,17),(9,1),(13,6143)],[(1,9),(3,899)])
        else
          (1,2,46,0,[(5,16),(7,64),(8,17),(9,16)],[(1,900),(3,9)])
      else
        bif i.blt 851 then
          (1,2,0,38,[(5,4),(7,1),(8,17),(9,8),(13,7167)],[(1,9),(3,901)])
        else
          (17,2,34,172,[(5,8),(7,4),(8,17),(9,2),(13,8190)],[(1,902),(19,903)])
    else
      bif i.blt 854 then
        bif i.blt 853 then
          (1,4,53,0,[(5,4),(7,64),(8,17),(9,32)],[(1,904),(5,5)])
        else
          (1,2,34,10,[(5,8),(7,4),(8,17),(9,2)],[(1,902),(3,9)])
      else
        bif i.blt 855 then
          (1,2,40,0,[(5,1),(7,16),(8,17),(9,2)],[(1,905),(3,9)])
        else
          (1,74,46,0,[(5,4),(7,64),(8,17),(9,2)],[(1,906),(3,9),(5,5),(15,5),(25,5),(75,5)])
  else
    bif i.blt 860 then
      bif i.blt 858 then
        bif i.blt 857 then
          (1,2,6,0,[(5,1),(7,64),(8,16),(9,64),(13,6143)],[(1,9),(3,907)])
        else
          (3,4,40,0,[(5,1),(7,8),(8,17),(9,128)],[(1,908),(7,7)])
      else
        bif i.blt 859 then
          (8,1,27,1878,[(5,4),(7,2),(8,34),(9,64)],[(1,9),(3,690),(9,9)])
        else
          (8,11,64,2306,[(5,4),(7,16),(8,136),(9,128)],[(1,909),(19,910)])
    else
      bif i.blt 862 then
        bif i.blt 861 then
          (2,1,44,1930,[(5,1),(7,4),(8,34),(9,32)],[(1,623),(3,9)])
        else
          (2,3,0,2226,[(5,1),(7,32),(8,8),(9,64),(13,8190)],[(1,5),(5,911)])
      else
        bif i.blt 863 then
          (12,1,46,0,[(5,16),(7,32),(8,34),(9,128),(13,8190)],[(1,912),(13,13)])
        else
          (24,5,11,1210,[(5,1),(7,1),(8,32),(9,32),(11,2031),(13,4079),(19,524263)],[(1,913),(29,914)])

private def table864 (i : Nat) : JumpBox :=
  bif i.blt 872 then
    bif i.blt 868 then
      bif i.blt 866 then
        bif i.blt 865 then
          (24,25,46,0,[(5,1),(7,64),(8,34),(9,128),(13,4095)],[(1,915),(7,7),(49,7)])
        else
          (2,1,35,0,[(5,16),(7,64),(8,34),(9,32)],[(1,825),(3,9)])
      else
        bif i.blt 867 then
          (2,1,29,0,[(5,2),(7,16),(8,34),(9,256)],[(1,916),(3,9)])
        else
          (2,3,15,0,[(5,8),(7,32),(8,136),(9,8),(13,8189)],[(1,917),(5,5)])
    else
      bif i.blt 870 then
        bif i.blt 869 then
          (2,1,35,0,[(5,1),(7,1),(8,34),(9,32)],[(1,918),(3,9)])
        else
          (2,3,0,52,[(5,1),(7,8),(8,136),(9,64),(13,8190)],[(1,5),(5,919)])
      else
        bif i.blt 871 then
          (2,1,23,44,[(5,16),(7,8),(8,34),(9,4)],[(1,920),(3,9)])
        else
          (2,19,0,26,[(5,4),(7,1),(8,136),(9,4),(13,8127)],[(1,7),(3,7),(7,921),(21,9)])
  else
    bif i.blt 876 then
      bif i.blt 874 then
        bif i.blt 873 then
          (4,1,42,0,[(5,8),(7,1),(8,34),(9,64)],[(1,922),(5,5)])
        else
          (2,1,29,0,[(5,2),(7,32),(8,34),(9,4)],[(1,923),(3,9)])
      else
        bif i.blt 875 then
          (74,1,35,0,[(5,8),(7,1),(8,34),(9,4)],[(1,924),(3,9),(5,5),(15,5),(25,5),(75,5)])
        else
          (2,3,15,0,[(5,8),(7,4),(8,128),(9,1),(13,8189)],[(1,925),(5,5)])
    else
      bif i.blt 878 then
        bif i.blt 877 then
          (4,1,29,0,[(5,2),(7,16),(8,34),(9,256)],[(1,916),(5,5)])
        else
          (11,1,53,1944,[(5,8),(7,32),(8,17),(9,256)],[(1,8),(2,8),(3,8),(4,632),(6,8),(12,9)])
      else
        bif i.blt 879 then
          (11,19,44,2160,[(5,2),(7,4),(8,68),(9,256)],[(1,8),(2,926),(3,8),(5,5),(6,9),(10,5),(15,5),(30,5)])
        else
          (3,5,0,2220,[(5,1),(7,8),(8,1),(9,4),(13,8159)],[(1,8),(2,8),(4,8),(8,927)])

private def table880 (i : Nat) : JumpBox :=
  bif i.blt 888 then
    bif i.blt 884 then
      bif i.blt 882 then
        bif i.blt 881 then
          (1,1,35,0,[(5,1),(7,64),(8,68),(9,256)],[(1,8),(2,928)])
        else
          (5,1,0,206,[(5,2),(7,2),(8,68),(9,64),(13,8190)],[(1,8),(2,9),(3,8),(6,929)])
      else
        bif i.blt 883 then
          (5,29,94,964,[(5,16),(7,2),(8,4),(9,128),(11,2046),(13,8063),(19,499711)],[(1,8),(2,930),(17,8),(34,931)])
        else
          (25,1,35,0,[(5,2),(7,1),(8,68),(9,256),(13,8190)],[(1,8),(2,885),(13,8),(26,13)])
    else
      bif i.blt 886 then
        bif i.blt 885 then
          (1,1,18,0,[(5,4),(7,32),(8,68),(9,1)],[(1,8),(2,932)])
        else
          (3,1,4,0,[(5,16),(7,64),(8,17),(9,16),(13,8187)],[(1,8),(2,8),(4,933)])
      else
        bif i.blt 887 then
          (1,1,24,0,[(5,2),(7,2),(8,68),(9,64)],[(1,8),(2,934)])
        else
          (3,5,17,46,[(5,1),(7,2),(8,17),(9,4),(13,8159)],[(1,8),(2,8),(4,935),(8,936)])
  else
    bif i.blt 892 then
      bif i.blt 890 then
        bif i.blt 889 then
          (1,1,12,78,[(5,1),(7,16),(8,68),(9,8)],[(1,8),(2,937)])
        else
          (19,7,42,0,[(5,16),(7,1),(8,68),(9,1),(13,8190)],[(1,8),(2,938),(13,8),(26,13)])
      else
        bif i.blt 891 then
          (1,1,31,0,[(5,16),(7,2),(8,68),(9,128)],[(1,8),(2,939)])
        else
          (1,1,18,0,[(5,4),(7,64),(8,68),(9,8)],[(1,8),(2,940)])
    else
      bif i.blt 894 then
        bif i.blt 893 then
          (1,1,24,0,[(5,16),(7,2),(8,68),(9,8)],[(1,8),(2,941)])
        else
          (3,1,4,0,[(5,16),(7,8),(8,1),(9,2),(13,8187)],[(1,8),(2,8),(4,942)])
      else
        bif i.blt 895 then
          (19,2,43,2184,[(5,8),(7,16),(8,17),(9,2)],[(1,943),(3,9),(7,7),(21,7)])
        else
          (5,8,43,2184,[(5,8),(7,16),(8,17),(9,2),(13,8190)],[(1,944),(13,13)])

private def table896 (i : Nat) : JumpBox :=
  bif i.blt 904 then
    bif i.blt 900 then
      bif i.blt 898 then
        bif i.blt 897 then
          (1,2,34,0,[(5,4),(7,2),(8,17),(9,2)],[(1,945),(3,9)])
        else
          (1,6,0,190,[(5,4),(7,1),(8,17),(9,8),(13,8127)],[(1,7),(7,946)])
      else
        bif i.blt 899 then
          (29,2,93,266,[(5,2),(7,8),(8,16),(9,1),(11,2043)],[(1,947),(31,948)])
        else
          (29,34,0,668,[(5,8),(7,1),(8,16),(9,32),(13,8187),(17,1),(19,522751)],[(1,7),(3,7),(7,949),(9,7),(21,9),(63,9)])
    else
      bif i.blt 902 then
        bif i.blt 901 then
          (1,2,17,0,[(5,16),(7,1),(8,17),(9,4)],[(1,950),(3,9)])
        else
          (1,4,23,0,[(5,8),(7,8),(8,17),(9,256),(13,8127)],[(1,951),(5,5)])
      else
        bif i.blt 903 then
          (1,2,23,0,[(5,8),(7,8),(8,17),(9,256)],[(1,952),(3,9)])
        else
          (5,4,36,0,[(5,16),(7,32),(8,17),(9,64)],[(1,9),(3,953),(9,9)])
  else
    bif i.blt 908 then
      bif i.blt 906 then
        bif i.blt 905 then
          (5,8,34,10,[(5,8),(7,4),(8,17),(9,2),(13,8190)],[(1,954),(13,13)])
        else
          (1,2,11,102,[(5,4),(7,64),(8,17),(9,32)],[(1,955),(3,9)])
      else
        bif i.blt 907 then
          (7,2,41,0,[(5,2),(7,4),(8,17),(9,4)],[(1,956),(3,9),(9,9)])
        else
          (1,2,30,0,[(5,2),(7,8),(8,17),(9,1)],[(1,9),(3,957)])
    else
      bif i.blt 910 then
        bif i.blt 909 then
          (1,2,17,0,[(5,16),(7,2),(8,17),(9,32)],[(1,958),(3,9)])
        else
          (1,2,23,20,[(5,2),(7,8),(8,17),(9,32)],[(1,959),(3,9)])
      else
        bif i.blt 911 then
          (1,4,23,0,[(5,8),(7,1),(8,16),(9,32),(13,8127)],[(1,960),(5,5)])
        else
          (2,1,32,2218,[(5,16),(7,32),(8,34),(9,4)],[(1,766),(3,9)])

private def table912 (i : Nat) : JumpBox :=
  bif i.blt 920 then
    bif i.blt 916 then
      bif i.blt 914 then
        bif i.blt 913 then
          (8,1,32,2218,[(5,16),(7,32),(8,34),(9,4)],[(1,766),(3,9),(9,9)])
        else
          (2,1,23,28,[(5,8),(7,4),(8,34),(9,4)],[(1,961),(3,9)])
      else
        bif i.blt 915 then
          (6,7,28,164,[(5,16),(7,1),(8,136),(9,2),(13,8190)],[(1,962),(13,13)])
        else
          (2,1,82,0,[(5,4),(7,16),(8,34),(9,2)],[(1,963),(3,9)])
    else
      bif i.blt 918 then
        bif i.blt 917 then
          (2,31,67,0,[(5,4),(7,64),(8,8),(9,16),(11,2046)],[(1,964),(3,9),(11,11),(33,9)])
        else
          (34,7,21,642,[(5,1),(7,1),(8,8),(9,8),(13,7679),(17,128),(19,327679)],[(1,965),(41,966)])
      else
        bif i.blt 919 then
          (2,1,6,0,[(5,1),(7,2),(8,34),(9,8)],[(1,9),(3,967)])
        else
          (4,1,12,0,[(5,16),(7,16),(8,34),(9,1),(13,8063)],[(1,866),(5,5)])
  else
    bif i.blt 924 then
      bif i.blt 922 then
        bif i.blt 921 then
          (2,1,12,0,[(5,16),(7,16),(8,34),(9,1)],[(1,9),(3,968)])
        else
          (4,3,45,0,[(5,4),(7,2),(8,136),(9,1)],[(1,969),(7,7)])
      else
        bif i.blt 923 then
          (8,1,23,44,[(5,16),(7,8),(8,34),(9,4)],[(1,920),(3,9),(9,9)])
        else
          (2,1,0,136,[(5,8),(7,1),(8,34),(9,64)],[(1,9),(3,970)])
    else
      bif i.blt 926 then
        bif i.blt 925 then
          (2,1,30,0,[(5,4),(7,8),(8,34),(9,8)],[(1,9),(3,971)])
        else
          (2,3,39,0,[(5,16),(7,64),(8,136),(9,8)],[(1,972),(5,5)])
      else
        bif i.blt 927 then
          (2,1,6,0,[(5,1),(7,4),(8,34),(9,64)],[(1,9),(3,973)])
        else
          (2,1,12,54,[(5,4),(7,16),(8,34),(9,64)],[(1,9),(3,974)])

private def table928 (i : Nat) : JumpBox :=
  bif i.blt 936 then
    bif i.blt 932 then
      bif i.blt 930 then
        bif i.blt 929 then
          (4,1,12,0,[(5,16),(7,2),(8,32),(9,64),(13,8063)],[(1,975),(5,5)])
        else
          (1,1,12,62,[(5,16),(7,8),(8,68),(9,8)],[(1,8),(2,976)])
      else
        bif i.blt 931 then
          (7,1,17,198,[(5,1),(7,2),(8,17),(9,4)],[(1,8),(2,8),(4,977),(8,978)])
        else
          (1,1,71,0,[(5,8),(7,32),(8,68),(9,4)],[(1,8),(2,979)])
    else
      bif i.blt 934 then
        bif i.blt 933 then
          (31,1,56,0,[(5,8),(7,1),(8,16),(9,32)],[(1,8),(2,8),(4,980),(8,8),(16,8),(32,8)])
        else
          (7,1,10,2,[(5,2),(7,2),(8,16),(9,16)],[(1,8),(2,8),(4,981),(8,8)])
      else
        bif i.blt 935 then
          (7,41,0,276,[(5,2),(7,64),(8,16),(9,256),(13,6143),(17,16384),(19,524284)],[(1,8),(2,8),(3,8),(4,982),(6,8),(8,8),(12,9),(16,8),(24,8),(48,8)])
        else
          (1,3,15,0,[(5,8),(7,16),(8,17),(9,64)],[(1,8),(2,8),(4,983)])
  else
    bif i.blt 940 then
      bif i.blt 938 then
        bif i.blt 937 then
          (1,3,21,0,[(5,4),(7,1),(8,17),(9,8)],[(1,8),(2,8),(4,984)])
        else
          (3,1,34,0,[(5,8),(7,4),(8,17),(9,2)],[(1,8),(2,8),(4,884)])
      else
        bif i.blt 939 then
          (1,3,0,150,[(5,2),(7,8),(8,17),(9,1)],[(1,8),(2,8),(4,985)])
        else
          (1,3,39,0,[(5,1),(7,64),(8,17),(9,64)],[(1,8),(2,8),(4,986)])
    else
      bif i.blt 942 then
        bif i.blt 941 then
          (3,1,28,0,[(5,1),(7,1),(8,17),(9,16)],[(1,8),(2,8),(4,987)])
        else
          (1,3,15,6,[(5,8),(7,32),(8,17),(9,1)],[(1,8),(2,8),(4,988)])
      else
        bif i.blt 943 then
          (1,3,21,68,[(5,1),(7,1),(8,17),(9,1)],[(1,8),(2,8),(4,989)])
        else
          (1,1,1,4,[(5,1),(7,4),(8,64),(9,128),(13,7935)],[(1,8),(2,990)])

private def table944 (i : Nat) : JumpBox :=
  bif i.blt 952 then
    bif i.blt 948 then
      bif i.blt 946 then
        bif i.blt 945 then
          (1,2,11,86,[(5,2),(7,32),(8,17),(9,32)],[(1,991),(3,9)])
        else
          (1,4,36,202,[(5,16),(7,32),(8,1),(9,64)],[(1,992),(5,5)])
      else
        bif i.blt 947 then
          (1,8,34,10,[(5,8),(7,4),(8,17),(9,2)],[(1,954),(3,9),(9,9)])
        else
          (1,2,70,0,[(5,1),(7,1),(8,17),(9,16)],[(1,993),(3,9)])
    else
      bif i.blt 950 then
        bif i.blt 949 then
          (1,4,75,0,[(5,4),(7,16),(8,17),(9,1)],[(1,994),(5,5)])
        else
          (1,4,29,6,[(5,1),(7,32),(8,17),(9,256)],[(1,5),(5,995)])
      else
        bif i.blt 951 then
          (41,4,0,280,[(5,1),(7,8),(8,1),(9,8),(13,8187),(17,2),(19,524239)],[(1,5),(3,5),(5,9),(9,5),(15,996),(45,9)])
        else
          (3,4,34,0,[(5,4),(7,2),(8,17),(9,2)],[(1,997),(7,7)])
  else
    bif i.blt 956 then
      bif i.blt 954 then
        bif i.blt 953 then
          (3,4,40,0,[(5,2),(7,16),(8,17),(9,128)],[(1,998),(7,7)])
        else
          (3,4,7,154,[(5,1),(7,1),(8,17),(9,16)],[(1,7),(7,999)])
      else
        bif i.blt 955 then
          (3,4,58,0,[(5,16),(7,8),(8,17),(9,2)],[(1,1000),(7,7)])
        else
          (1,4,47,0,[(5,16),(7,16),(8,17),(9,256)],[(1,1001),(5,5)])
    else
      bif i.blt 958 then
        bif i.blt 957 then
          (3,4,34,10,[(5,4),(7,4),(8,17),(9,16)],[(1,1002),(7,7)])
        else
          (3,4,40,72,[(5,16),(7,16),(8,17),(9,16)],[(1,1003),(7,7)])
      else
        bif i.blt 959 then
          (1,2,0,28,[(5,4),(7,16),(8,1),(9,1),(13,7167)],[(1,9),(3,1004)])
        else
          (2,1,0,120,[(5,4),(7,64),(8,34),(9,64)],[(1,9),(3,1005)])

private def table960 (i : Nat) : JumpBox :=
  bif i.blt 968 then
    bif i.blt 964 then
      bif i.blt 962 then
        bif i.blt 961 then
          (4,1,25,236,[(5,1),(7,64),(8,2),(9,128)],[(1,5),(5,1006)])
        else
          (2,1,59,0,[(5,2),(7,2),(8,34),(9,32)],[(1,1007),(3,9)])
      else
        bif i.blt 963 then
          (4,1,64,0,[(5,8),(7,32),(8,34),(9,2)],[(1,1008),(5,5)])
        else
          (4,5,58,0,[(5,1),(7,8),(8,34),(9,16)],[(1,1009),(3,9),(9,9)])
    else
      bif i.blt 966 then
        bif i.blt 965 then
          (4,15,11,174,[(5,1),(7,16),(8,128),(9,1),(13,8175),(17,65536),(19,524284)],[(1,1010),(19,19)])
        else
          (4,1,23,28,[(5,8),(7,4),(8,34),(9,4)],[(1,961),(5,5)])
      else
        bif i.blt 967 then
          (4,1,29,0,[(5,4),(7,32),(8,34),(9,256)],[(1,1011),(5,5)])
        else
          (4,7,56,128,[(5,4),(7,1),(8,136),(9,4)],[(1,1012),(11,1013)])
  else
    bif i.blt 972 then
      bif i.blt 970 then
        bif i.blt 969 then
          (4,1,47,6,[(5,1),(7,16),(8,34),(9,4)],[(1,5),(5,1014)])
        else
          (4,1,36,6,[(5,1),(7,32),(8,34),(9,1)],[(1,5),(5,1015)])
      else
        bif i.blt 971 then
          (4,1,23,44,[(5,8),(7,8),(8,34),(9,32)],[(1,1016),(5,5)])
        else
          (4,1,29,106,[(5,1),(7,32),(8,34),(9,32)],[(1,5),(5,1017)])
    else
      bif i.blt 974 then
        bif i.blt 973 then
          (2,3,0,42,[(5,1),(7,1),(8,8),(9,8),(13,8190)],[(1,5),(5,1018)])
        else
          (1,3,0,134,[(5,1),(7,4),(8,17),(9,1)],[(1,8),(2,8),(4,1019)])
      else
        bif i.blt 975 then
          (1,5,54,230,[(5,1),(7,16),(8,64),(9,8)],[(1,8),(2,9),(3,8),(6,1020)])
        else
          (1,1,48,0,[(5,4),(7,4),(8,68),(9,64)],[(1,8),(2,1021)])

private def table976 (i : Nat) : JumpBox :=
  bif i.blt 984 then
    bif i.blt 980 then
      bif i.blt 978 then
        bif i.blt 977 then
          (1,1,53,0,[(5,16),(7,64),(8,68),(9,4)],[(1,8),(2,1022)])
        else
          (5,1,47,0,[(5,2),(7,16),(8,68),(9,32)],[(1,8),(2,1023),(3,8),(6,9)])
      else
        bif i.blt 979 then
          (15,1,0,208,[(5,2),(7,32),(8,1),(9,2),(13,8159),(17,1),(19,524283)],[(1,8),(2,8),(4,8),(8,1024),(16,1025)])
        else
          (1,1,18,0,[(5,8),(7,64),(8,68),(9,1)],[(1,8),(2,1026)])
    else
      bif i.blt 982 then
        bif i.blt 981 then
          (7,1,45,36,[(5,8),(7,2),(8,17),(9,8)],[(1,8),(2,8),(4,1027),(8,1028)])
        else
          (7,11,82,62,[(5,8),(7,16),(8,68),(9,16)],[(1,8),(2,1029),(3,8),(6,9),(9,8),(18,9)])
      else
        bif i.blt 983 then
          (1,5,76,0,[(5,1),(7,4),(8,68),(9,128)],[(1,8),(2,1030),(3,8),(6,9)])
        else
          (1,5,65,0,[(5,1),(7,8),(8,68),(9,32)],[(1,8),(2,1031),(3,8),(6,9)])
  else
    bif i.blt 988 then
      bif i.blt 986 then
        bif i.blt 985 then
          (1,1,12,78,[(5,16),(7,16),(8,68),(9,64)],[(1,8),(2,1032)])
        else
          (1,5,58,100,[(5,1),(7,8),(8,68),(9,2)],[(1,8),(2,1033),(3,8),(6,9)])
      else
        bif i.blt 987 then
          (3,5,0,36,[(5,1),(7,32),(8,1),(9,256),(13,8159)],[(1,8),(2,8),(4,8),(8,1034)])
        else
          (3,4,11,138,[(5,16),(7,64),(8,17),(9,16)],[(1,1035),(7,7)])
    else
      bif i.blt 990 then
        bif i.blt 989 then
          (5,6,93,214,[(5,2),(7,8),(8,16),(9,1)],[(1,1036),(11,1037)])
        else
          (1,2,47,0,[(5,16),(7,16),(8,17),(9,256)],[(1,1038),(3,9)])
      else
        bif i.blt 991 then
          (1,2,52,0,[(5,2),(7,2),(8,17),(9,16)],[(1,1039),(3,9)])
        else
          (1,2,46,0,[(5,8),(7,64),(8,17),(9,128)],[(1,1040),(3,9)])

private def table992 (i : Nat) : JumpBox :=
  bif i.blt 1000 then
    bif i.blt 996 then
      bif i.blt 994 then
        bif i.blt 993 then
          (1,8,0,172,[(5,16),(7,64),(8,17),(9,1),(13,8190),(17,256),(19,523263)],[(1,9),(3,9),(9,1041)])
        else
          (1,16,11,92,[(5,4),(7,1),(8,17),(9,256),(17,65536),(19,262143)],[(1,1042),(17,17)])
      else
        bif i.blt 995 then
          (1,2,17,0,[(5,1),(7,2),(8,17),(9,4)],[(1,1043),(3,9)])
        else
          (1,4,64,0,[(5,4),(7,32),(8,17),(9,128)],[(1,1044),(5,5)])
    else
      bif i.blt 998 then
        bif i.blt 997 then
          (1,8,41,0,[(5,2),(7,4),(8,17),(9,4)],[(1,1045),(3,9),(9,9)])
        else
          (11,2,81,86,[(5,1),(7,64),(8,17),(9,64)],[(1,1046),(13,1047)])
      else
        bif i.blt 999 then
          (5,2,75,0,[(5,4),(7,16),(8,17),(9,1)],[(1,1048),(7,7)])
        else
          (5,2,64,0,[(5,4),(7,32),(8,17),(9,128)],[(1,1049),(7,7)])
  else
    bif i.blt 1004 then
      bif i.blt 1002 then
        bif i.blt 1001 then
          (1,2,11,102,[(5,2),(7,64),(8,17),(9,256)],[(1,1050),(3,9)])
        else
          (5,2,57,124,[(5,4),(7,32),(8,17),(9,8)],[(1,1051),(7,7)])
      else
        bif i.blt 1003 then
          (5,8,46,0,[(5,8),(7,64),(8,17),(9,128),(13,8190)],[(1,1052),(13,13)])
        else
          (4,1,0,172,[(5,1),(7,1),(8,34),(9,32)],[(1,5),(5,1053)])
    else
      bif i.blt 1006 then
        bif i.blt 1005 then
          (6,1,82,0,[(5,4),(7,16),(8,34),(9,2)],[(1,963),(7,7)])
        else
          (6,11,11,148,[(5,4),(7,1),(8,128),(9,4),(11,2015)],[(1,1054),(17,1055)])
      else
        bif i.blt 1007 then
          (2,1,36,0,[(5,1),(7,32),(8,34),(9,1)],[(1,9),(3,1056)])
        else
          (2,1,41,0,[(5,4),(7,4),(8,34),(9,32)],[(1,1057),(3,9)])

private def table1008 (i : Nat) : JumpBox :=
  bif i.blt 1016 then
    bif i.blt 1012 then
      bif i.blt 1010 then
        bif i.blt 1009 then
          (2,1,35,0,[(5,16),(7,1),(8,34),(9,256)],[(1,1058),(3,9)])
        else
          (8,9,0,126,[(5,8),(7,2),(8,34),(9,1),(13,7679),(17,1),(19,524286)],[(1,17),(17,1059)])
      else
        bif i.blt 1011 then
          (16,1,0,126,[(5,8),(7,2),(8,34),(9,1),(17,1),(19,524286)],[(1,17),(17,1060)])
        else
          (2,1,6,0,[(5,2),(7,4),(8,34),(9,8)],[(1,9),(3,1061)])
    else
      bif i.blt 1014 then
        bif i.blt 1013 then
          (4,1,53,0,[(5,8),(7,64),(8,34),(9,256)],[(1,1062),(5,5)])
        else
          (8,1,30,0,[(5,4),(7,8),(8,34),(9,8)],[(1,9),(3,971),(9,9)])
      else
        bif i.blt 1015 then
          (2,1,70,0,[(5,2),(7,1),(8,34),(9,128)],[(1,1063),(3,9)])
        else
          (2,13,64,0,[(5,8),(7,32),(8,34),(9,2)],[(1,1064),(3,9),(5,5),(15,5)])
  else
    bif i.blt 1020 then
      bif i.blt 1018 then
        bif i.blt 1017 then
          (2,1,64,0,[(5,8),(7,32),(8,34),(9,2)],[(1,1008),(3,9)])
        else
          (2,1,53,0,[(5,8),(7,64),(8,34),(9,256)],[(1,1062),(3,9)])
      else
        bif i.blt 1019 then
          (2,1,0,136,[(5,4),(7,1),(8,34),(9,1)],[(1,9),(3,1065)])
        else
          (2,1,46,158,[(5,8),(7,64),(8,34),(9,16)],[(1,1066),(3,9)])
    else
      bif i.blt 1022 then
        bif i.blt 1021 then
          (8,1,35,0,[(5,16),(7,1),(8,34),(9,256)],[(1,1058),(3,9),(9,9)])
        else
          (1,5,1,166,[(5,1),(7,32),(8,68),(9,2)],[(1,8),(2,1067),(3,8),(6,9)])
      else
        bif i.blt 1023 then
          (11,1,0,162,[(5,8),(7,2),(8,17),(9,8)],[(1,8),(2,8),(3,8),(4,9),(6,8),(12,1068)])
        else
          (11,17,0,22,[(5,16),(7,8),(8,1),(9,2),(11,2046)],[(1,8),(2,8),(4,1069),(7,7),(14,7),(28,7)])

private def table1024 (i : Nat) : JumpBox :=
  bif i.blt 1032 then
    bif i.blt 1028 then
      bif i.blt 1026 then
        bif i.blt 1025 then
          (1,3,45,0,[(5,8),(7,2),(8,17),(9,8)],[(1,8),(2,8),(4,1070)])
        else
          (1,1,30,0,[(5,8),(7,8),(8,68),(9,64)],[(1,8),(2,1071)])
      else
        bif i.blt 1027 then
          (1,1,24,0,[(5,1),(7,2),(8,68),(9,1)],[(1,8),(2,1072)])
        else
          (9,17,47,0,[(5,1),(7,16),(8,68),(9,256),(13,8190),(19,393215)],[(1,8),(2,1073),(13,8),(26,13)])
    else
      bif i.blt 1030 then
        bif i.blt 1029 then
          (1,17,47,0,[(5,1),(7,16),(8,68),(9,256),(19,393215)],[(1,8),(2,1073),(3,8),(6,9),(9,8),(18,9)])
        else
          (1,3,15,6,[(5,16),(7,32),(8,17),(9,64)],[(1,8),(2,8),(4,1074)])
      else
        bif i.blt 1031 then
          (1,1,42,0,[(5,16),(7,1),(8,68),(9,1)],[(1,8),(2,1075)])
        else
          (1,1,59,0,[(5,4),(7,2),(8,68),(9,256)],[(1,8),(2,1076)])
  else
    bif i.blt 1036 then
      bif i.blt 1034 then
        bif i.blt 1033 then
          (13,1,53,0,[(5,16),(7,64),(8,68),(9,4)],[(1,8),(2,1022),(7,7),(14,7)])
        else
          (1,3,0,150,[(5,1),(7,8),(8,17),(9,8)],[(1,8),(2,8),(4,1077)])
      else
        bif i.blt 1035 then
          (1,1,35,192,[(5,16),(7,1),(8,68),(9,32)],[(1,8),(2,1078)])
        else
          (5,2,0,190,[(5,4),(7,1),(8,17),(9,8)],[(1,7),(7,1079)])
    else
      bif i.blt 1038 then
        bif i.blt 1037 then
          (1,12,81,86,[(5,1),(7,64),(8,17),(9,64)],[(1,1080),(13,1081)])
        else
          (17,4,0,26,[(5,8),(7,1),(8,16),(9,32),(11,2031)],[(1,7),(3,7),(7,1082),(21,9)])
      else
        bif i.blt 1039 then
          (3,4,64,0,[(5,4),(7,32),(8,17),(9,128)],[(1,1044),(7,7)])
        else
          (1,2,29,0,[(5,1),(7,32),(8,17),(9,256)],[(1,1083),(3,9)])

private def table1040 (i : Nat) : JumpBox :=
  bif i.blt 1048 then
    bif i.blt 1044 then
      bif i.blt 1042 then
        bif i.blt 1041 then
          (1,2,23,0,[(5,4),(7,8),(8,17),(9,4)],[(1,1084),(3,9)])
        else
          (17,2,46,0,[(5,4),(7,64),(8,17),(9,2),(19,524286)],[(1,1085),(19,19)])
      else
        bif i.blt 1043 then
          (3,4,34,10,[(5,8),(7,4),(8,17),(9,2)],[(1,1086),(7,7)])
        else
          (1,2,41,0,[(5,2),(7,4),(8,17),(9,4)],[(1,956),(3,9)])
    else
      bif i.blt 1046 then
        bif i.blt 1045 then
          (1,2,58,0,[(5,16),(7,8),(8,17),(9,2)],[(1,1087),(3,9)])
        else
          (3,4,7,154,[(5,16),(7,1),(8,17),(9,128)],[(1,7),(7,1088)])
      else
        bif i.blt 1047 then
          (1,2,34,216,[(5,2),(7,4),(8,17),(9,128)],[(1,1089),(3,9)])
        else
          (2,7,28,164,[(5,16),(7,1),(8,136),(9,2)],[(1,962),(3,9),(9,9)])
  else
    bif i.blt 1052 then
      bif i.blt 1050 then
        bif i.blt 1049 then
          (12,1,70,86,[(5,2),(7,1),(8,34),(9,128)],[(1,1063),(13,1090)])
        else
          (12,13,64,0,[(5,8),(7,32),(8,34),(9,2)],[(1,1064),(5,5),(25,5)])
      else
        bif i.blt 1051 then
          (4,7,21,0,[(5,1),(7,1),(8,8),(9,8),(11,2046)],[(1,965),(11,11)])
        else
          (2,1,18,0,[(5,2),(7,64),(8,34),(9,1)],[(1,9),(3,1091)])
    else
      bif i.blt 1054 then
        bif i.blt 1053 then
          (2,1,12,0,[(5,8),(7,16),(8,34),(9,8)],[(1,9),(3,1092)])
        else
          (2,1,35,0,[(5,8),(7,1),(8,34),(9,4)],[(1,924),(3,9)])
      else
        bif i.blt 1055 then
          (4,1,23,44,[(5,16),(7,8),(8,34),(9,4)],[(1,920),(5,5)])
        else
          (2,1,47,0,[(5,1),(7,16),(8,34),(9,4)],[(1,1093),(3,9)])

private def table1056 (i : Nat) : JumpBox :=
  bif i.blt 1064 then
    bif i.blt 1060 then
      bif i.blt 1058 then
        bif i.blt 1057 then
          (4,7,56,128,[(5,2),(7,1),(8,136),(9,32)],[(1,1094),(11,1095)])
        else
          (2,1,23,250,[(5,4),(7,8),(8,34),(9,256)],[(1,1096),(3,9)])
      else
        bif i.blt 1059 then
          (1,13,53,0,[(5,16),(7,64),(8,68),(9,4)],[(1,8),(2,1097),(7,7),(14,7)])
        else
          (1,3,27,0,[(5,16),(7,4),(8,17),(9,8)],[(1,8),(2,8),(4,1098)])
    else
      bif i.blt 1062 then
        bif i.blt 1061 then
          (1,3,21,0,[(5,2),(7,1),(8,17),(9,64)],[(1,8),(2,8),(4,1099)])
        else
          (1,1,36,0,[(5,2),(7,32),(8,68),(9,8)],[(1,8),(2,1100)])
      else
        bif i.blt 1063 then
          (7,1,45,36,[(5,4),(7,2),(8,17),(9,64)],[(1,8),(2,8),(4,1101),(8,1102)])
        else
          (7,11,82,62,[(5,4),(7,16),(8,68),(9,128)],[(1,8),(2,1103),(3,8),(6,9),(9,8),(18,9)])
  else
    bif i.blt 1068 then
      bif i.blt 1066 then
        bif i.blt 1065 then
          (1,1,12,284,[(5,8),(7,16),(8,68),(9,1)],[(1,8),(2,1104)])
        else
          (13,2,52,0,[(5,2),(7,2),(8,17),(9,16)],[(1,1039),(3,9),(5,5),(15,5)])
      else
        bif i.blt 1067 then
          (3,4,46,0,[(5,8),(7,64),(8,17),(9,128)],[(1,1105),(7,7)])
        else
          (3,4,40,0,[(5,1),(7,16),(8,17),(9,2)],[(1,1106),(7,7)])
    else
      bif i.blt 1070 then
        bif i.blt 1069 then
          (1,2,35,0,[(5,8),(7,1),(8,17),(9,32)],[(1,1107),(3,9)])
        else
          (1,4,64,0,[(5,2),(7,32),(8,17),(9,2)],[(1,1108),(5,5)])
      else
        bif i.blt 1071 then
          (1,8,41,0,[(5,1),(7,4),(8,17),(9,32)],[(1,1109),(3,9),(9,9)])
        else
          (11,2,81,86,[(5,16),(7,64),(8,17),(9,1)],[(1,1110),(13,1111)])

private def table1072 (i : Nat) : JumpBox :=
  bif i.blt 1080 then
    bif i.blt 1076 then
      bif i.blt 1074 then
        bif i.blt 1073 then
          (1,2,11,308,[(5,1),(7,64),(8,17),(9,4)],[(1,1112),(3,9)])
        else
          (4,1,35,0,[(5,16),(7,1),(8,34),(9,256)],[(1,1058),(5,5)])
      else
        bif i.blt 1075 then
          (4,1,29,0,[(5,2),(7,32),(8,34),(9,4)],[(1,923),(5,5)])
        else
          (2,1,24,0,[(5,16),(7,2),(8,34),(9,64)],[(1,9),(3,1113)])
    else
      bif i.blt 1078 then
        bif i.blt 1077 then
          (4,1,53,0,[(5,4),(7,64),(8,34),(9,4)],[(1,1114),(5,5)])
        else
          (8,1,30,0,[(5,2),(7,8),(8,34),(9,64)],[(1,9),(3,1115),(9,9)])
      else
        bif i.blt 1079 then
          (2,1,70,0,[(5,1),(7,1),(8,34),(9,2)],[(1,1116),(3,9)])
        else
          (2,13,64,0,[(5,4),(7,32),(8,34),(9,16)],[(1,1117),(3,9),(5,5),(15,5)])
  else
    bif i.blt 1084 then
      bif i.blt 1082 then
        bif i.blt 1081 then
          (2,1,0,342,[(5,2),(7,1),(8,34),(9,8)],[(1,9),(3,1118)])
        else
          (1,3,33,0,[(5,4),(7,16),(8,17),(9,1)],[(1,8),(2,8),(4,1119)])
      else
        bif i.blt 1083 then
          (1,1,42,0,[(5,8),(7,1),(8,68),(9,8)],[(1,8),(2,1120)])
        else
          (1,3,39,0,[(5,16),(7,64),(8,17),(9,1)],[(1,8),(2,8),(4,1121)])
    else
      bif i.blt 1086 then
        bif i.blt 1085 then
          (1,1,59,0,[(5,2),(7,2),(8,68),(9,4)],[(1,8),(2,1122)])
        else
          (13,1,53,0,[(5,8),(7,64),(8,68),(9,32)],[(1,8),(2,1123),(7,7),(14,7)])
      else
        bif i.blt 1087 then
          (1,3,0,356,[(5,16),(7,8),(8,17),(9,64)],[(1,8),(2,8),(4,1124)])
        else
          (3,4,52,0,[(5,2),(7,2),(8,17),(9,16)],[(1,1125),(7,7)])

private def table1088 (i : Nat) : JumpBox :=
  bif i.blt 1096 then
    bif i.blt 1092 then
      bif i.blt 1090 then
        bif i.blt 1089 then
          (1,2,41,0,[(5,1),(7,4),(8,17),(9,32)],[(1,1126),(3,9)])
        else
          (3,4,58,0,[(5,8),(7,8),(8,17),(9,16)],[(1,1127),(7,7)])
      else
        bif i.blt 1091 then
          (1,2,58,0,[(5,8),(7,8),(8,17),(9,16)],[(1,1128),(3,9)])
        else
          (1,2,52,0,[(5,1),(7,2),(8,17),(9,128)],[(1,1129),(3,9)])
    else
      bif i.blt 1094 then
        bif i.blt 1093 then
          (3,4,0,360,[(5,8),(7,1),(8,17),(9,2)],[(1,7),(7,1130)])
        else
          (4,1,41,0,[(5,4),(7,4),(8,34),(9,32)],[(1,1057),(5,5)])
      else
        bif i.blt 1095 then
          (2,1,30,0,[(5,2),(7,8),(8,34),(9,64)],[(1,9),(3,1115)])
        else
          (4,1,47,0,[(5,16),(7,16),(8,34),(9,32)],[(1,1131),(5,5)])
  else
    bif i.blt 1100 then
      bif i.blt 1098 then
        bif i.blt 1097 then
          (2,1,47,0,[(5,16),(7,16),(8,34),(9,32)],[(1,1131),(3,9)])
        else
          (2,1,41,0,[(5,2),(7,4),(8,34),(9,256)],[(1,1132),(3,9)])
      else
        bif i.blt 1099 then
          (4,7,11,334,[(5,1),(7,1),(8,136),(9,256)],[(1,1133),(11,1134)])
        else
          (1,1,36,0,[(5,1),(7,32),(8,68),(9,64)],[(1,8),(2,1135)])
    else
      bif i.blt 1102 then
        bif i.blt 1101 then
          (1,1,30,0,[(5,4),(7,8),(8,68),(9,1)],[(1,8),(2,1136)])
        else
          (7,1,0,368,[(5,2),(7,2),(8,17),(9,1)],[(1,8),(2,8),(4,1137),(8,1138)])
      else
        bif i.blt 1103 then
          (7,11,85,62,[(5,2),(7,16),(8,68),(9,2)],[(1,8),(2,1139),(3,8),(6,9),(9,8),(18,9)])
        else
          (1,2,35,0,[(5,4),(7,1),(8,17),(9,256)],[(1,1140),(3,9)])

private def table1104 (i : Nat) : JumpBox :=
  bif i.blt 1112 then
    bif i.blt 1108 then
      bif i.blt 1106 then
        bif i.blt 1105 then
          (1,2,29,0,[(5,16),(7,32),(8,17),(9,4)],[(1,1141),(3,9)])
        else
          (1,4,0,372,[(5,1),(7,32),(8,17),(9,16)],[(1,5),(5,1142)])
      else
        bif i.blt 1107 then
          (1,8,11,332,[(5,16),(7,4),(8,17),(9,256)],[(1,1143),(3,9),(9,9)])
        else
          (11,2,84,86,[(5,8),(7,64),(8,17),(9,8)],[(1,1144),(13,1145)])
    else
      bif i.blt 1110 then
        bif i.blt 1109 then
          (2,1,24,0,[(5,8),(7,2),(8,34),(9,1)],[(1,9),(3,1146)])
        else
          (2,1,18,0,[(5,1),(7,64),(8,34),(9,8)],[(1,9),(3,1147)])
      else
        bif i.blt 1111 then
          (4,5,0,366,[(5,1),(7,8),(8,34),(9,1)],[(1,9),(3,9),(9,1148)])
        else
          (8,1,0,366,[(5,1),(7,8),(8,34),(9,1)],[(1,9),(3,9),(9,1149)])
  else
    bif i.blt 1116 then
      bif i.blt 1114 then
        bif i.blt 1113 then
          (2,1,73,0,[(5,16),(7,1),(8,34),(9,16)],[(1,1150),(3,9)])
        else
          (2,13,67,0,[(5,2),(7,32),(8,34),(9,128)],[(1,1151),(3,9),(5,5),(15,5)])
      else
        bif i.blt 1115 then
          (1,3,33,0,[(5,2),(7,16),(8,17),(9,8)],[(1,8),(2,8),(4,1152)])
        else
          (1,3,27,0,[(5,8),(7,4),(8,17),(9,64)],[(1,8),(2,8),(4,1153)])
    else
      bif i.blt 1118 then
        bif i.blt 1117 then
          (5,9,39,320,[(5,16),(7,32),(8,68),(9,1)],[(1,8),(2,1154),(7,7),(14,7)])
        else
          (1,9,39,320,[(5,16),(7,32),(8,68),(9,1)],[(1,8),(2,1154),(5,5),(10,5)])
      else
        bif i.blt 1119 then
          (1,1,62,0,[(5,1),(7,2),(8,68),(9,32)],[(1,8),(2,1155)])
        else
          (13,1,56,0,[(5,4),(7,64),(8,68),(9,256)],[(1,8),(2,1156),(7,7),(14,7)])

private def table1120 (i : Nat) : JumpBox :=
  bif i.blt 1128 then
    bif i.blt 1124 then
      bif i.blt 1122 then
        bif i.blt 1121 then
          (3,4,52,0,[(5,1),(7,2),(8,17),(9,128)],[(1,1157),(7,7)])
        else
          (3,4,46,0,[(5,4),(7,64),(8,17),(9,2)],[(1,1158),(7,7)])
      else
        bif i.blt 1123 then
          (9,2,38,344,[(5,2),(7,1),(8,17),(9,4)],[(1,80),(11,1159)])
        else
          (1,2,61,0,[(5,4),(7,8),(8,17),(9,128)],[(1,74),(3,9)])
    else
      bif i.blt 1126 then
        bif i.blt 1125 then
          (1,2,55,0,[(5,16),(7,2),(8,17),(9,2)],[(1,1160),(3,9)])
        else
          (4,1,41,0,[(5,2),(7,4),(8,34),(9,256)],[(1,1132),(5,5)])
      else
        bif i.blt 1127 then
          (4,1,35,0,[(5,8),(7,1),(8,34),(9,4)],[(1,924),(5,5)])
        else
          (2,11,64,278,[(5,4),(7,16),(8,136),(9,16),(11,2031)],[(1,1161),(13,1162)])
  else
    bif i.blt 1132 then
      bif i.blt 1130 then
        bif i.blt 1129 then
          (2,1,44,0,[(5,1),(7,4),(8,34),(9,4)],[(1,1163),(3,9)])
        else
          (11,1,53,0,[(5,8),(7,32),(8,17),(9,32)],[(1,8),(2,8),(3,8),(4,1164),(6,8),(12,9)])
      else
        bif i.blt 1131 then
          (11,13,0,192,[(5,1),(7,8),(8,17),(9,256),(11,1983)],[(1,8),(2,8),(3,8),(4,1165),(6,8),(8,1166),(12,9),(24,9)])
        else
          (1,1,33,0,[(5,2),(7,8),(8,68),(9,8)],[(1,8),(2,1167)])
    else
      bif i.blt 1134 then
        bif i.blt 1133 then
          (1,4,72,0,[(5,4),(7,4),(8,17),(9,1)],[(1,1168),(5,5)])
        else
          (13,4,11,196,[(5,16),(7,1),(8,17),(9,8),(11,1023)],[(1,1169),(17,1170)])
      else
        bif i.blt 1135 then
          (13,8,43,156,[(5,8),(7,16),(8,17),(9,128)],[(1,1171),(3,9),(7,7),(21,7)])
        else
          (1,2,32,0,[(5,8),(7,32),(8,17),(9,32)],[(1,1172),(3,9)])

private def table1136 (i : Nat) : JumpBox :=
  bif i.blt 1144 then
    bif i.blt 1140 then
      bif i.blt 1138 then
        bif i.blt 1137 then
          (4,1,61,0,[(5,8),(7,8),(8,34),(9,2)],[(1,110),(5,5)])
        else
          (4,1,0,230,[(5,1),(7,2),(8,34),(9,16),(11,2046)],[(1,5),(5,1173)])
      else
        bif i.blt 1139 then
          (4,17,89,0,[(5,2),(7,8),(8,34),(9,4)],[(1,1174),(3,9),(7,7),(21,7)])
        else
          (8,1,32,190,[(5,16),(7,32),(8,34),(9,256)],[(1,133),(3,9),(9,9)])
    else
      bif i.blt 1142 then
        bif i.blt 1141 then
          (2,1,21,0,[(5,16),(7,64),(8,34),(9,64)],[(1,9),(3,1175)])
        else
          (1,5,21,224,[(5,1),(7,64),(8,68),(9,1),(11,2015)],[(1,8),(2,9),(3,8),(6,1176)])
      else
        bif i.blt 1143 then
          (17,1,78,16,[(5,4),(7,16),(8,68),(9,8)],[(1,8),(2,9),(3,8),(6,1177),(9,8),(18,9)])
        else
          (1,3,30,8,[(5,4),(7,4),(8,17),(9,1)],[(1,8),(2,8),(4,1178)])
  else
    bif i.blt 1148 then
      bif i.blt 1146 then
        bif i.blt 1145 then
          (5,6,60,208,[(5,2),(7,32),(8,17),(9,64),(11,2046)],[(1,1179),(11,11)])
        else
          (1,6,117,0,[(5,8),(7,8),(8,17),(9,1)],[(1,1180),(7,7)])
      else
        bif i.blt 1147 then
          (3,4,49,12,[(5,2),(7,64),(8,17),(9,16)],[(1,1181),(7,7)])
        else
          (6,1,49,242,[(5,4),(7,64),(8,34),(9,128)],[(1,1182),(7,7)])
    else
      bif i.blt 1150 then
        bif i.blt 1149 then
          (6,1,106,0,[(5,16),(7,16),(8,34),(9,2)],[(1,1183),(7,7)])
        else
          (4,1,38,46,[(5,4),(7,1),(8,34),(9,32)],[(1,119),(5,5)])
      else
        bif i.blt 1151 then
          (1,1,38,276,[(5,8),(7,1),(8,68),(9,256)],[(1,8),(2,1184)])
        else
          (1,1,95,0,[(5,1),(7,32),(8,68),(9,4)],[(1,8),(2,1185)])

private def table1152 (i : Nat) : JumpBox :=
  bif i.blt 1156 then
    bif i.blt 1154 then
      bif i.blt 1153 then
        (1,2,37,300,[(5,1),(7,4),(8,17),(9,2)],[(1,1186),(3,9)])
      else
        (1,2,94,0,[(5,4),(7,1),(8,17),(9,16)],[(1,1187),(3,9)])
    else
      bif i.blt 1155 then
        (2,1,26,334,[(5,2),(7,8),(8,34),(9,4)],[(1,145),(3,9)])
      else
        (2,1,83,0,[(5,8),(7,2),(8,34),(9,32)],[(1,1188),(3,9)])
  else
    bif i.blt 1158 then
      bif i.blt 1157 then
        (1,1,72,0,[(5,16),(7,4),(8,68),(9,64)],[(1,8),(2,1189)])
      else
        (1,2,71,0,[(5,2),(7,16),(8,17),(9,256)],[(1,1190),(3,9)])
    else
      bif i.blt 1159 then
        (2,1,60,0,[(5,4),(7,32),(8,34),(9,1)],[(1,9),(3,1191)])
      else
        bif i.blt 1160 then
          (1,3,69,0,[(5,1),(7,2),(8,17),(9,8)],[(1,8),(2,8),(4,1192)])
        else
          (3,4,88,0,[(5,16),(7,32),(8,17),(9,128)],[(1,164),(7,7)])

private def catalogue (i : Nat) : JumpBox :=
  bif (i / 16).blt 36 then
    bif (i / 16).blt 18 then
      bif (i / 16).blt 9 then
        bif (i / 16).blt 4 then
          bif (i / 16).blt 2 then
            bif (i / 16).blt 1 then
              table0 i
            else
              table16 i
          else
            bif (i / 16).blt 3 then
              table32 i
            else
              table48 i
        else
          bif (i / 16).blt 6 then
            bif (i / 16).blt 5 then
              table64 i
            else
              table80 i
          else
            bif (i / 16).blt 7 then
              table96 i
            else
              bif (i / 16).blt 8 then
                table112 i
              else
                table128 i
      else
        bif (i / 16).blt 13 then
          bif (i / 16).blt 11 then
            bif (i / 16).blt 10 then
              table144 i
            else
              table160 i
          else
            bif (i / 16).blt 12 then
              table176 i
            else
              table192 i
        else
          bif (i / 16).blt 15 then
            bif (i / 16).blt 14 then
              table208 i
            else
              table224 i
          else
            bif (i / 16).blt 16 then
              table240 i
            else
              bif (i / 16).blt 17 then
                table256 i
              else
                table272 i
    else
      bif (i / 16).blt 27 then
        bif (i / 16).blt 22 then
          bif (i / 16).blt 20 then
            bif (i / 16).blt 19 then
              table288 i
            else
              table304 i
          else
            bif (i / 16).blt 21 then
              table320 i
            else
              table336 i
        else
          bif (i / 16).blt 24 then
            bif (i / 16).blt 23 then
              table352 i
            else
              table368 i
          else
            bif (i / 16).blt 25 then
              table384 i
            else
              bif (i / 16).blt 26 then
                table400 i
              else
                table416 i
      else
        bif (i / 16).blt 31 then
          bif (i / 16).blt 29 then
            bif (i / 16).blt 28 then
              table432 i
            else
              table448 i
          else
            bif (i / 16).blt 30 then
              table464 i
            else
              table480 i
        else
          bif (i / 16).blt 33 then
            bif (i / 16).blt 32 then
              table496 i
            else
              table512 i
          else
            bif (i / 16).blt 34 then
              table528 i
            else
              bif (i / 16).blt 35 then
                table544 i
              else
                table560 i
  else
    bif (i / 16).blt 54 then
      bif (i / 16).blt 45 then
        bif (i / 16).blt 40 then
          bif (i / 16).blt 38 then
            bif (i / 16).blt 37 then
              table576 i
            else
              table592 i
          else
            bif (i / 16).blt 39 then
              table608 i
            else
              table624 i
        else
          bif (i / 16).blt 42 then
            bif (i / 16).blt 41 then
              table640 i
            else
              table656 i
          else
            bif (i / 16).blt 43 then
              table672 i
            else
              bif (i / 16).blt 44 then
                table688 i
              else
                table704 i
      else
        bif (i / 16).blt 49 then
          bif (i / 16).blt 47 then
            bif (i / 16).blt 46 then
              table720 i
            else
              table736 i
          else
            bif (i / 16).blt 48 then
              table752 i
            else
              table768 i
        else
          bif (i / 16).blt 51 then
            bif (i / 16).blt 50 then
              table784 i
            else
              table800 i
          else
            bif (i / 16).blt 52 then
              table816 i
            else
              bif (i / 16).blt 53 then
                table832 i
              else
                table848 i
    else
      bif (i / 16).blt 63 then
        bif (i / 16).blt 58 then
          bif (i / 16).blt 56 then
            bif (i / 16).blt 55 then
              table864 i
            else
              table880 i
          else
            bif (i / 16).blt 57 then
              table896 i
            else
              table912 i
        else
          bif (i / 16).blt 60 then
            bif (i / 16).blt 59 then
              table928 i
            else
              table944 i
          else
            bif (i / 16).blt 61 then
              table960 i
            else
              bif (i / 16).blt 62 then
                table976 i
              else
                table992 i
      else
        bif (i / 16).blt 68 then
          bif (i / 16).blt 65 then
            bif (i / 16).blt 64 then
              table1008 i
            else
              table1024 i
          else
            bif (i / 16).blt 66 then
              table1040 i
            else
              bif (i / 16).blt 67 then
                table1056 i
              else
                table1072 i
        else
          bif (i / 16).blt 70 then
            bif (i / 16).blt 69 then
              table1088 i
            else
              table1104 i
          else
            bif (i / 16).blt 71 then
              table1120 i
            else
              bif (i / 16).blt 72 then
                table1136 i
              else
                table1152 i


private def intervalClosed (a₀ b₀ : Nat) : Prop :=
  ∀ i, a₀ ≤ i → i < b₀ → rowClosed catalogue 1161 i = true

private theorem joinIntervals {u v w : Nat} (hl : intervalClosed u v) (hr : intervalClosed v w) :
    intervalClosed u w := by
  intro i hu hw
  rcases Nat.lt_or_ge i v with h|h
  · exact hl i hu h
  · exact hr i h hw

private theorem checkedChunk {u n : Nat} (h : runRows catalogue 1161 u n = true) :
    intervalClosed u (u+n) := fun i x y => chunkSound _ _ _ _ i h x y

private theorem rows0 : runRows catalogue 1161 0 8 = true := by decide +kernel

private theorem rows8 : runRows catalogue 1161 8 8 = true := by decide +kernel

private theorem rows16 : runRows catalogue 1161 16 8 = true := by decide +kernel

private theorem rows24 : runRows catalogue 1161 24 8 = true := by decide +kernel

private theorem rows32 : runRows catalogue 1161 32 8 = true := by decide +kernel

private theorem rows40 : runRows catalogue 1161 40 8 = true := by decide +kernel

private theorem rows48 : runRows catalogue 1161 48 8 = true := by decide +kernel

private theorem rows56 : runRows catalogue 1161 56 8 = true := by decide +kernel

private theorem rows64 : runRows catalogue 1161 64 8 = true := by decide +kernel

private theorem rows72 : runRows catalogue 1161 72 8 = true := by decide +kernel

private theorem rows80 : runRows catalogue 1161 80 8 = true := by decide +kernel

private theorem rows88 : runRows catalogue 1161 88 8 = true := by decide +kernel

private theorem rows96 : runRows catalogue 1161 96 8 = true := by decide +kernel

private theorem rows104 : runRows catalogue 1161 104 8 = true := by decide +kernel

private theorem rows112 : runRows catalogue 1161 112 8 = true := by decide +kernel

private theorem rows120 : runRows catalogue 1161 120 8 = true := by decide +kernel

private theorem rows128 : runRows catalogue 1161 128 8 = true := by decide +kernel

private theorem rows136 : runRows catalogue 1161 136 8 = true := by decide +kernel

private theorem rows144 : runRows catalogue 1161 144 8 = true := by decide +kernel

private theorem rows152 : runRows catalogue 1161 152 8 = true := by decide +kernel

private theorem rows160 : runRows catalogue 1161 160 8 = true := by decide +kernel

private theorem rows168 : runRows catalogue 1161 168 8 = true := by decide +kernel

private theorem rows176 : runRows catalogue 1161 176 8 = true := by decide +kernel

private theorem rows184 : runRows catalogue 1161 184 8 = true := by decide +kernel

private theorem rows192 : runRows catalogue 1161 192 8 = true := by decide +kernel

private theorem rows200 : runRows catalogue 1161 200 8 = true := by decide +kernel

private theorem rows208 : runRows catalogue 1161 208 8 = true := by decide +kernel

private theorem rows216 : runRows catalogue 1161 216 8 = true := by decide +kernel

private theorem rows224 : runRows catalogue 1161 224 8 = true := by decide +kernel

private theorem rows232 : runRows catalogue 1161 232 8 = true := by decide +kernel

private theorem rows240 : runRows catalogue 1161 240 8 = true := by decide +kernel

private theorem rows248 : runRows catalogue 1161 248 8 = true := by decide +kernel

private theorem rows256 : runRows catalogue 1161 256 8 = true := by decide +kernel

private theorem rows264 : runRows catalogue 1161 264 8 = true := by decide +kernel

private theorem rows272 : runRows catalogue 1161 272 8 = true := by decide +kernel

private theorem rows280 : runRows catalogue 1161 280 8 = true := by decide +kernel

private theorem rows288 : runRows catalogue 1161 288 8 = true := by decide +kernel

private theorem rows296 : runRows catalogue 1161 296 8 = true := by decide +kernel

private theorem rows304 : runRows catalogue 1161 304 8 = true := by decide +kernel

private theorem rows312 : runRows catalogue 1161 312 8 = true := by decide +kernel

private theorem rows320 : runRows catalogue 1161 320 8 = true := by decide +kernel

private theorem rows328 : runRows catalogue 1161 328 8 = true := by decide +kernel

private theorem rows336 : runRows catalogue 1161 336 8 = true := by decide +kernel

private theorem rows344 : runRows catalogue 1161 344 8 = true := by decide +kernel

private theorem rows352 : runRows catalogue 1161 352 8 = true := by decide +kernel

private theorem rows360 : runRows catalogue 1161 360 8 = true := by decide +kernel

private theorem rows368 : runRows catalogue 1161 368 8 = true := by decide +kernel

private theorem rows376 : runRows catalogue 1161 376 8 = true := by decide +kernel

private theorem rows384 : runRows catalogue 1161 384 8 = true := by decide +kernel

private theorem rows392 : runRows catalogue 1161 392 8 = true := by decide +kernel

private theorem rows400 : runRows catalogue 1161 400 8 = true := by decide +kernel

private theorem rows408 : runRows catalogue 1161 408 8 = true := by decide +kernel

private theorem rows416 : runRows catalogue 1161 416 8 = true := by decide +kernel

private theorem rows424 : runRows catalogue 1161 424 8 = true := by decide +kernel

private theorem rows432 : runRows catalogue 1161 432 8 = true := by decide +kernel

private theorem rows440 : runRows catalogue 1161 440 8 = true := by decide +kernel

private theorem rows448 : runRows catalogue 1161 448 8 = true := by decide +kernel

private theorem rows456 : runRows catalogue 1161 456 8 = true := by decide +kernel

private theorem rows464 : runRows catalogue 1161 464 8 = true := by decide +kernel

private theorem rows472 : runRows catalogue 1161 472 8 = true := by decide +kernel

private theorem rows480 : runRows catalogue 1161 480 8 = true := by decide +kernel

private theorem rows488 : runRows catalogue 1161 488 8 = true := by decide +kernel

private theorem rows496 : runRows catalogue 1161 496 8 = true := by decide +kernel

private theorem rows504 : runRows catalogue 1161 504 8 = true := by decide +kernel

private theorem rows512 : runRows catalogue 1161 512 8 = true := by decide +kernel

private theorem rows520 : runRows catalogue 1161 520 8 = true := by decide +kernel

private theorem rows528 : runRows catalogue 1161 528 8 = true := by decide +kernel

private theorem rows536 : runRows catalogue 1161 536 8 = true := by decide +kernel

private theorem rows544 : runRows catalogue 1161 544 8 = true := by decide +kernel

private theorem rows552 : runRows catalogue 1161 552 8 = true := by decide +kernel

private theorem rows560 : runRows catalogue 1161 560 8 = true := by decide +kernel

private theorem rows568 : runRows catalogue 1161 568 8 = true := by decide +kernel

private theorem rows576 : runRows catalogue 1161 576 8 = true := by decide +kernel

private theorem rows584 : runRows catalogue 1161 584 8 = true := by decide +kernel

private theorem rows592 : runRows catalogue 1161 592 8 = true := by decide +kernel

private theorem rows600 : runRows catalogue 1161 600 8 = true := by decide +kernel

private theorem rows608 : runRows catalogue 1161 608 8 = true := by decide +kernel

private theorem rows616 : runRows catalogue 1161 616 8 = true := by decide +kernel

private theorem rows624 : runRows catalogue 1161 624 8 = true := by decide +kernel

private theorem rows632 : runRows catalogue 1161 632 8 = true := by decide +kernel

private theorem rows640 : runRows catalogue 1161 640 8 = true := by decide +kernel

private theorem rows648 : runRows catalogue 1161 648 8 = true := by decide +kernel

private theorem rows656 : runRows catalogue 1161 656 8 = true := by decide +kernel

private theorem rows664 : runRows catalogue 1161 664 8 = true := by decide +kernel

private theorem rows672 : runRows catalogue 1161 672 8 = true := by decide +kernel

private theorem rows680 : runRows catalogue 1161 680 8 = true := by decide +kernel

private theorem rows688 : runRows catalogue 1161 688 8 = true := by decide +kernel

private theorem rows696 : runRows catalogue 1161 696 8 = true := by decide +kernel

private theorem rows704 : runRows catalogue 1161 704 8 = true := by decide +kernel

private theorem rows712 : runRows catalogue 1161 712 8 = true := by decide +kernel

private theorem rows720 : runRows catalogue 1161 720 8 = true := by decide +kernel

private theorem rows728 : runRows catalogue 1161 728 8 = true := by decide +kernel

private theorem rows736 : runRows catalogue 1161 736 8 = true := by decide +kernel

private theorem rows744 : runRows catalogue 1161 744 8 = true := by decide +kernel

private theorem rows752 : runRows catalogue 1161 752 8 = true := by decide +kernel

private theorem rows760 : runRows catalogue 1161 760 8 = true := by decide +kernel

private theorem rows768 : runRows catalogue 1161 768 8 = true := by decide +kernel

private theorem rows776 : runRows catalogue 1161 776 8 = true := by decide +kernel

private theorem rows784 : runRows catalogue 1161 784 8 = true := by decide +kernel

private theorem rows792 : runRows catalogue 1161 792 8 = true := by decide +kernel

private theorem rows800 : runRows catalogue 1161 800 8 = true := by decide +kernel

private theorem rows808 : runRows catalogue 1161 808 8 = true := by decide +kernel

private theorem rows816 : runRows catalogue 1161 816 8 = true := by decide +kernel

private theorem rows824 : runRows catalogue 1161 824 8 = true := by decide +kernel

private theorem rows832 : runRows catalogue 1161 832 8 = true := by decide +kernel

private theorem rows840 : runRows catalogue 1161 840 8 = true := by decide +kernel

private theorem rows848 : runRows catalogue 1161 848 8 = true := by decide +kernel

private theorem rows856 : runRows catalogue 1161 856 8 = true := by decide +kernel

private theorem rows864 : runRows catalogue 1161 864 8 = true := by decide +kernel

private theorem rows872 : runRows catalogue 1161 872 8 = true := by decide +kernel

private theorem rows880 : runRows catalogue 1161 880 8 = true := by decide +kernel

private theorem rows888 : runRows catalogue 1161 888 8 = true := by decide +kernel

private theorem rows896 : runRows catalogue 1161 896 8 = true := by decide +kernel

private theorem rows904 : runRows catalogue 1161 904 8 = true := by decide +kernel

private theorem rows912 : runRows catalogue 1161 912 8 = true := by decide +kernel

private theorem rows920 : runRows catalogue 1161 920 8 = true := by decide +kernel

private theorem rows928 : runRows catalogue 1161 928 8 = true := by decide +kernel

private theorem rows936 : runRows catalogue 1161 936 8 = true := by decide +kernel

private theorem rows944 : runRows catalogue 1161 944 8 = true := by decide +kernel

private theorem rows952 : runRows catalogue 1161 952 8 = true := by decide +kernel

private theorem rows960 : runRows catalogue 1161 960 8 = true := by decide +kernel

private theorem rows968 : runRows catalogue 1161 968 8 = true := by decide +kernel

private theorem rows976 : runRows catalogue 1161 976 8 = true := by decide +kernel

private theorem rows984 : runRows catalogue 1161 984 8 = true := by decide +kernel

private theorem rows992 : runRows catalogue 1161 992 8 = true := by decide +kernel

private theorem rows1000 : runRows catalogue 1161 1000 8 = true := by decide +kernel

private theorem rows1008 : runRows catalogue 1161 1008 8 = true := by decide +kernel

private theorem rows1016 : runRows catalogue 1161 1016 8 = true := by decide +kernel

private theorem rows1024 : runRows catalogue 1161 1024 8 = true := by decide +kernel

private theorem rows1032 : runRows catalogue 1161 1032 8 = true := by decide +kernel

private theorem rows1040 : runRows catalogue 1161 1040 8 = true := by decide +kernel

private theorem rows1048 : runRows catalogue 1161 1048 8 = true := by decide +kernel

private theorem rows1056 : runRows catalogue 1161 1056 8 = true := by decide +kernel

private theorem rows1064 : runRows catalogue 1161 1064 8 = true := by decide +kernel

private theorem rows1072 : runRows catalogue 1161 1072 8 = true := by decide +kernel

private theorem rows1080 : runRows catalogue 1161 1080 8 = true := by decide +kernel

private theorem rows1088 : runRows catalogue 1161 1088 8 = true := by decide +kernel

private theorem rows1096 : runRows catalogue 1161 1096 8 = true := by decide +kernel

private theorem rows1104 : runRows catalogue 1161 1104 8 = true := by decide +kernel

private theorem rows1112 : runRows catalogue 1161 1112 8 = true := by decide +kernel

private theorem rows1120 : runRows catalogue 1161 1120 8 = true := by decide +kernel

private theorem rows1128 : runRows catalogue 1161 1128 8 = true := by decide +kernel

private theorem rows1136 : runRows catalogue 1161 1136 8 = true := by decide +kernel

private theorem rows1144 : runRows catalogue 1161 1144 8 = true := by decide +kernel

private theorem rows1152 : runRows catalogue 1161 1152 8 = true := by decide +kernel

private theorem rows1160 : runRows catalogue 1161 1160 1 = true := by decide +kernel

private theorem group0 : intervalClosed 0 128 :=
  (joinIntervals (joinIntervals (joinIntervals (joinIntervals (checkedChunk rows0)
      (checkedChunk rows8))
      (joinIntervals (checkedChunk rows16)
      (checkedChunk rows24)))
      (joinIntervals (joinIntervals (checkedChunk rows32)
      (checkedChunk rows40))
      (joinIntervals (checkedChunk rows48)
      (checkedChunk rows56))))
      (joinIntervals (joinIntervals (joinIntervals (checkedChunk rows64)
      (checkedChunk rows72))
      (joinIntervals (checkedChunk rows80)
      (checkedChunk rows88)))
      (joinIntervals (joinIntervals (checkedChunk rows96)
      (checkedChunk rows104))
      (joinIntervals (checkedChunk rows112)
      (checkedChunk rows120)))))

private theorem group16 : intervalClosed 128 256 :=
  (joinIntervals (joinIntervals (joinIntervals (joinIntervals (checkedChunk rows128)
      (checkedChunk rows136))
      (joinIntervals (checkedChunk rows144)
      (checkedChunk rows152)))
      (joinIntervals (joinIntervals (checkedChunk rows160)
      (checkedChunk rows168))
      (joinIntervals (checkedChunk rows176)
      (checkedChunk rows184))))
      (joinIntervals (joinIntervals (joinIntervals (checkedChunk rows192)
      (checkedChunk rows200))
      (joinIntervals (checkedChunk rows208)
      (checkedChunk rows216)))
      (joinIntervals (joinIntervals (checkedChunk rows224)
      (checkedChunk rows232))
      (joinIntervals (checkedChunk rows240)
      (checkedChunk rows248)))))

private theorem group32 : intervalClosed 256 384 :=
  (joinIntervals (joinIntervals (joinIntervals (joinIntervals (checkedChunk rows256)
      (checkedChunk rows264))
      (joinIntervals (checkedChunk rows272)
      (checkedChunk rows280)))
      (joinIntervals (joinIntervals (checkedChunk rows288)
      (checkedChunk rows296))
      (joinIntervals (checkedChunk rows304)
      (checkedChunk rows312))))
      (joinIntervals (joinIntervals (joinIntervals (checkedChunk rows320)
      (checkedChunk rows328))
      (joinIntervals (checkedChunk rows336)
      (checkedChunk rows344)))
      (joinIntervals (joinIntervals (checkedChunk rows352)
      (checkedChunk rows360))
      (joinIntervals (checkedChunk rows368)
      (checkedChunk rows376)))))

private theorem group48 : intervalClosed 384 512 :=
  (joinIntervals (joinIntervals (joinIntervals (joinIntervals (checkedChunk rows384)
      (checkedChunk rows392))
      (joinIntervals (checkedChunk rows400)
      (checkedChunk rows408)))
      (joinIntervals (joinIntervals (checkedChunk rows416)
      (checkedChunk rows424))
      (joinIntervals (checkedChunk rows432)
      (checkedChunk rows440))))
      (joinIntervals (joinIntervals (joinIntervals (checkedChunk rows448)
      (checkedChunk rows456))
      (joinIntervals (checkedChunk rows464)
      (checkedChunk rows472)))
      (joinIntervals (joinIntervals (checkedChunk rows480)
      (checkedChunk rows488))
      (joinIntervals (checkedChunk rows496)
      (checkedChunk rows504)))))

private theorem group64 : intervalClosed 512 640 :=
  (joinIntervals (joinIntervals (joinIntervals (joinIntervals (checkedChunk rows512)
      (checkedChunk rows520))
      (joinIntervals (checkedChunk rows528)
      (checkedChunk rows536)))
      (joinIntervals (joinIntervals (checkedChunk rows544)
      (checkedChunk rows552))
      (joinIntervals (checkedChunk rows560)
      (checkedChunk rows568))))
      (joinIntervals (joinIntervals (joinIntervals (checkedChunk rows576)
      (checkedChunk rows584))
      (joinIntervals (checkedChunk rows592)
      (checkedChunk rows600)))
      (joinIntervals (joinIntervals (checkedChunk rows608)
      (checkedChunk rows616))
      (joinIntervals (checkedChunk rows624)
      (checkedChunk rows632)))))

private theorem group80 : intervalClosed 640 768 :=
  (joinIntervals (joinIntervals (joinIntervals (joinIntervals (checkedChunk rows640)
      (checkedChunk rows648))
      (joinIntervals (checkedChunk rows656)
      (checkedChunk rows664)))
      (joinIntervals (joinIntervals (checkedChunk rows672)
      (checkedChunk rows680))
      (joinIntervals (checkedChunk rows688)
      (checkedChunk rows696))))
      (joinIntervals (joinIntervals (joinIntervals (checkedChunk rows704)
      (checkedChunk rows712))
      (joinIntervals (checkedChunk rows720)
      (checkedChunk rows728)))
      (joinIntervals (joinIntervals (checkedChunk rows736)
      (checkedChunk rows744))
      (joinIntervals (checkedChunk rows752)
      (checkedChunk rows760)))))

private theorem group96 : intervalClosed 768 896 :=
  (joinIntervals (joinIntervals (joinIntervals (joinIntervals (checkedChunk rows768)
      (checkedChunk rows776))
      (joinIntervals (checkedChunk rows784)
      (checkedChunk rows792)))
      (joinIntervals (joinIntervals (checkedChunk rows800)
      (checkedChunk rows808))
      (joinIntervals (checkedChunk rows816)
      (checkedChunk rows824))))
      (joinIntervals (joinIntervals (joinIntervals (checkedChunk rows832)
      (checkedChunk rows840))
      (joinIntervals (checkedChunk rows848)
      (checkedChunk rows856)))
      (joinIntervals (joinIntervals (checkedChunk rows864)
      (checkedChunk rows872))
      (joinIntervals (checkedChunk rows880)
      (checkedChunk rows888)))))

private theorem group112 : intervalClosed 896 1024 :=
  (joinIntervals (joinIntervals (joinIntervals (joinIntervals (checkedChunk rows896)
      (checkedChunk rows904))
      (joinIntervals (checkedChunk rows912)
      (checkedChunk rows920)))
      (joinIntervals (joinIntervals (checkedChunk rows928)
      (checkedChunk rows936))
      (joinIntervals (checkedChunk rows944)
      (checkedChunk rows952))))
      (joinIntervals (joinIntervals (joinIntervals (checkedChunk rows960)
      (checkedChunk rows968))
      (joinIntervals (checkedChunk rows976)
      (checkedChunk rows984)))
      (joinIntervals (joinIntervals (checkedChunk rows992)
      (checkedChunk rows1000))
      (joinIntervals (checkedChunk rows1008)
      (checkedChunk rows1016)))))

private theorem group128 : intervalClosed 1024 1152 :=
  (joinIntervals (joinIntervals (joinIntervals (joinIntervals (checkedChunk rows1024)
      (checkedChunk rows1032))
      (joinIntervals (checkedChunk rows1040)
      (checkedChunk rows1048)))
      (joinIntervals (joinIntervals (checkedChunk rows1056)
      (checkedChunk rows1064))
      (joinIntervals (checkedChunk rows1072)
      (checkedChunk rows1080))))
      (joinIntervals (joinIntervals (joinIntervals (checkedChunk rows1088)
      (checkedChunk rows1096))
      (joinIntervals (checkedChunk rows1104)
      (checkedChunk rows1112)))
      (joinIntervals (joinIntervals (checkedChunk rows1120)
      (checkedChunk rows1128))
      (joinIntervals (checkedChunk rows1136)
      (checkedChunk rows1144)))))

private theorem group144 : intervalClosed 1152 1161 :=
  (joinIntervals (checkedChunk rows1152)
      (checkedChunk rows1160))


private theorem completeCheck : coversAll catalogue 1161 :=
  fun i hi => (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals (joinIntervals group0 group16) group32) group48) group64) group80) group96) group112) group128) group144) i (Nat.zero_le i) hi

private theorem firstState : occupies (catalogue 0) 0 := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  unfold fits
  decide +kernel

private theorem startupCost : lowCost (catalogue 0) ≤ 64 := by decide +kernel

theorem Opn.windowBounds :
    ∀ m k : ℕ, 10*a m + 21*k ≤ 10*a (m+k) + 117 ∧
      10*a (m+k) ≤ 10*a m + 44*k + 3104 := by
  exact affineBounds catalogue 1161 completeCheck (by decide) firstState startupCost
