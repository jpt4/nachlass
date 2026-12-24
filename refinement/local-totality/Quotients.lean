/-
Comparison with Willard 2001, Appendix A, (79)-(81), both with
successor alone and with the addition primitive of LFCS. The first half is independent
of actual arithmetic. The second checks the arithmetic hypotheses.
-/
import Thinning
set_option autoImplicit false

namespace Quotients
open Thinning

variable {U : Type}

-- J₀ and the common shape of (80) and (81). The implication is
-- inside the scope of ∃, as on p. 46. A fixed two gives a default.
def initial (sub : U → U → U) : SetP U :=
  fun x => ∀ u, ∃ z, x = sub z u

def nextCut (P : SetP U) (E : U → U → U → Prop) : SetP U :=
  fun x => P x ∧ ∀ u, ∃ z, P u → (P z ∧ E x u z)

def second (sub : U → U → U) (E₀ E₁ : U → U → U → Prop) :=
  nextCut (nextCut (initial sub) E₀) E₁

theorem next_iff {P Q : SetP U} (two : U) (E : U → U → U → Prop)
    (eqv : ∀ x, P x ↔ Q x) (x : U) : nextCut P E x ↔ Thin Q E x := by
  constructor
  · intro a
    refine ⟨(eqv x).mp a.1, ?_⟩
    intro u hu
    obtain ⟨z,b⟩ := a.2 u
    have c := b ((eqv u).mpr hu)
    exact ⟨z,(eqv z).mp c.1,c.2⟩
  · intro a
    refine ⟨(eqv x).mpr a.1, ?_⟩
    intro u
    by_cases hu : P u
    · obtain ⟨z,hz,b⟩ := a.2 u ((eqv u).mp hu)
      exact ⟨z,fun _ => ⟨(eqv z).mpr hz,b⟩⟩
    · exact ⟨two,fun t => False.elim (hu t)⟩

-- Successor alone supplies an initial region where there is room
-- for doubling. None of these universal laws presupposes addition.
structure Difference (le : Rel U) (one two : U) (pad : U → U)
    (sub : U → U → U) (B : U → U → U → Prop) : Prop where
  twice : ∀ u v w, sub v u = one → sub w v = one → sub w u = two
  shorten : ∀ x y z u, le y x → x = sub z u → ∃ w, le w z ∧ y = sub w u
  padded : ∀ u, pad u = u ∨ pad u = two
  room : ∀ u w, pad u = sub w (pad u) → B two u w
  shift : ∀ u w p v r, pad u = sub w (pad u) →
    pad u = sub v p → pad u = sub r v → w = sub r p

theorem succSeed {le : Rel U} {one two : U} {pad : U → U}
    {sub : U → U → U} {B : U → U → U → Prop}
    (a : Difference le one two pad sub B)
    (succ : ∀ u, ∃ v, sub v u = one) :
    Seed le two (initial sub) B := by
  have base : initial sub two := by
    intro u
    obtain ⟨v,hv⟩ := succ u
    obtain ⟨w,hw⟩ := succ v
    exact ⟨w,(a.twice u v w hv hw).symm⟩
  refine ⟨?_,base,?_⟩
  · intro x y hx hy u
    obtain ⟨z,hz⟩ := hx u
    obtain ⟨w,_,hw⟩ := a.shorten x y z u hy hz
    exact ⟨w,hw⟩
  · intro u hu
    have h : initial sub (pad u) := by
      rcases a.padded u with e|e
      · exact e.symm ▸ hu
      · exact e.symm ▸ base
    obtain ⟨w,hw⟩ := h (pad u)
    refine ⟨w,?_,a.room u w hw⟩
    intro p
    obtain ⟨v,hv⟩ := h p
    obtain ⟨r,hr⟩ := h v
    exact ⟨r,a.shift u w p v r hw hv hr⟩

theorem initial_all {add sub : U → U → U}
    (diff : ∀ x u, sub (add x u) u = x) :
    ∀ x, initial sub x ↔ True :=
  fun x => ⟨fun _ => trivial,fun _ u => ⟨add x u,(diff x u).symm⟩⟩

-- The two comparison hypotheses are lists of universal bounded-matrix
-- laws. They mention neither the cuts nor unbounded totality.
structure Bridge (le : Rel U) (two : U) (pad : U → U)
    (E₀ E₁ : U → U → U → Prop) (B : Nat → U → U → U → Prop) : Prop where
  first : Comparison le two pad (B 0) E₀
  second : Comparison le two pad (B 1) E₁

variable {le : Rel U} {two : U} {pad : U → U} {P : SetP U}
    {sub : U → U → U} {E₀ E₁ : U → U → U → Prop}
    {B : Nat → U → U → U → Prop} {S : Nat → Rel U}

theorem cut_iff (a : Ladder 1 le two B S) (seed : Seed le two P (B 0))
    (j₀ : ∀ x, initial sub x ↔ P x)
    (b : Bridge le two pad E₀ E₁ B) (x : U) :
    second sub E₀ E₁ x ↔ Cut P B 1 x := by
  obtain ⟨d₀,t₀,_⟩ := climb a seed 0 (by decide)
  have j₁ : ∀ v, nextCut (initial sub) E₀ v ↔ Cut P B 0 v :=
    fun v => (next_iff two E₀ j₀ v).trans
      (compareThin b.first seed.down t₀ d₀ v)
  obtain ⟨d₁,t₁,_⟩ := climb a seed 1 (by decide)
  exact (next_iff two E₁ j₁ x).trans (compareThin b.second d₀ t₁ d₁ x)

-- A finite, fixed-level entailment. The only input law mentioning G
-- apart from uniqueness is the bounded extraction after four steps.
theorem localOne (a : Ladder 1 le two B S) (seed : Seed le two P (B 0))
    (j₀ : ∀ x, initial sub x ↔ P x) (b : Bridge le two pad E₀ E₁ B)
    (G : Rel U) (ex : Fits le (S 1) G 4)
    (uniq : ∀ x y z, G x y → G x z → y = z) :
    Down le (second sub E₀ E₁) ∧ second sub E₀ E₁ two ∧
    Within (second sub E₀ E₁) G ∧ Preserves (second sub E₀ E₁) G := by
  have e := cut_iff a seed j₀ b
  obtain ⟨d,t,w,p⟩ := supply 1 4 a seed G ex uniq
  refine ⟨fun x y hx hy => (e y).mpr (d x y ((e x).mp hx) hy),
    (e two).mpr t, ?_, ?_⟩
  · intro x hx
    obtain ⟨y,hy,g⟩ := w x ((e x).mp hx)
    exact ⟨y,(e y).mpr hy,g⟩
  · exact fun x y hx g => (e y).mpr (p x y ((e x).mp hx) g)

theorem successorOnly {one : U}
    (a : Ladder 1 le two B S) (d : Difference le one two pad sub (B 0))
    (succ : ∀ u, ∃ v, sub v u = one) (b : Bridge le two pad E₀ E₁ B)
    (G : Rel U) (ex : Fits le (S 1) G 4)
    (uniq : ∀ x y z, G x y → G x z → y = z) :
    Down le (second sub E₀ E₁) ∧ second sub E₀ E₁ two ∧
    Within (second sub E₀ E₁) G ∧ Preserves (second sub E₀ E₁) G :=
  localOne a (succSeed d succ) (fun _ => Iff.rfl) b G ex uniq

end Quotients

namespace Standard
open Thinning Quotients

-- The zero-denominator convention is Willard's, not Nat.div's.
def divide (r d : Nat) := if d = 0 then r else r / d

-- ceil(log₂(x+1)) is the bit length of x, with length 0 for 0.
def bits (x : Nat) := if x = 0 then 0 else x.log2 + 1

def exactTest (v : Nat → Nat) (x u z : Nat) := v x = divide (v z) (v u)

theorem bits_spec (x : Nat) : x+1 ≤ 2^(bits x) ∧
    ∀ n, x+1 ≤ 2^n → bits x ≤ n := by
  by_cases h : x = 0
  · subst x
    simp [bits]
  rw [bits, if_neg h]
  refine ⟨Nat.lt_log2_self, ?_⟩
  intro n hn
  exact (Nat.log2_lt h).mpr hn

-- A coordinate can realize any smaller value below the current bound.
structure Coordinate (k : Nat) (v : Nat → Nat) : Prop where
  low : ∀ x, 2 ≤ x → height k x ≤ v x
  high : ∀ x, v x ≤ 2 * height k x
  allBelow : ∀ w r, r ≤ v w → ∃ t, t ≤ w ∧ v t = r

theorem idCoord : Coordinate 0 id := by
  constructor
  · intro x hx; exact Nat.le_of_eq (Nat.max_eq_right hx)
  · intro x; simp only [id,height]; omega
  · exact fun _ r hr => ⟨r,hr,rfl⟩

theorem bitsCoord : Coordinate 1 bits := by
  constructor
  · intro x hx
    have a : 1 ≤ x.log2 := (Nat.le_log2 (by omega)).mpr (by show 2 ≤ x; omega)
    rw [height,height,Nat.max_eq_right hx,h,bits,if_neg (by omega)]
    omega
  · intro x
    have a := floor2 1 x
    by_cases b : 2 ≤ x
    · rw [height,height,Nat.max_eq_right b,h,bits,if_neg (by omega)]
      omega
    · have := Nat.log2_le_self x
      unfold bits
      split <;> omega
  · intro w r hr
    by_cases z : r = 0
    · exact ⟨0,Nat.zero_le _,by simp [bits,z]⟩
    · have nw : w ≠ 0 := by intro e; rw [e] at hr; simp [bits] at hr; contradiction
      rw [bits,if_neg nw] at hr
      have u : r-1 ≤ w.log2 := by omega
      have p := Nat.pow_pos (n:=r-1) (by decide : 0 < 2)
      refine ⟨2^(r-1), (Nat.le_log2 nw).mp u, ?_⟩
      rw [bits,if_neg (Nat.ne_of_gt p),Nat.log2_two_pow]
      omega

theorem compareCoord {k : Nat} {v : Nat → Nat} (c : Coordinate k v) :
    Comparison (· ≤ ·) 2 (max 2) (budget k) (exactTest v) := by
  constructor
  · intro x; omega
  · intro u; omega
  · intro x u z w hx e s
    have hu := c.low (max 2 u) (Nat.le_max_left _ _)
    rw [dropMax] at hu
    have pos := Nat.lt_of_lt_of_le (show 0 < height k u from
      Nat.lt_of_lt_of_le (by decide) (floor2 k u)) hu
    rw [exactTest,divide,if_neg (Nat.ne_of_gt pos)] at e
    have a := (Nat.le_div_iff_mul_le pos).mp (Nat.le_of_eq e)
    rw [budget,htTwo] at s
    exact Nat.le_trans (Nat.mul_le_mul (c.low x hx) hu)
      (Nat.le_trans a (Nat.le_trans (c.high z) s))
  · intro x u z t w b s r
    rw [budget,htTwo] at s r
    unfold budget at b
    have t2 := floor2 k z
    have w2 : 2 ≤ w := by
      apply Nat.le_of_not_le
      intro h
      have a := htMono k (show w ≤ 2 by omega)
      rw [htTwo] at a
      omega
    have high := c.low w w2
    have mul : v x * max 1 (v u) ≤ v w := by
      have hu := c.high u
      have := floor2 k u
      have a := Nat.mul_le_mul (c.high x)
        (show max 1 (v u) ≤ 2 * height k u by omega)
      rw [Nat.mul_mul_mul_comm] at a
      omega
    obtain ⟨y,hy,eqn⟩ := c.allBelow w _ mul
    refine ⟨y,hy,?_⟩
    rw [exactTest,eqn,divide]
    split
    · rename_i hv; simp [hv]
    · rename_i hv
      rw [Nat.max_eq_right (show 1 ≤ v u by omega), Nat.mul_div_cancel _ (by omega)]

theorem difference : Difference (· ≤ ·) 1 2 (max 2) (· - ·) (budget 0) := by
  constructor
  · intro u v w a b; omega
  · intro x y z u hy hz
    by_cases t : y = 0
    · exact ⟨0,by omega,by omega⟩
    exact ⟨y+u,by omega,by omega⟩
  · intro u; omega
  · intro u w a; rw [budget,htTwo,height,height]; omega
  · intro u w p v r a b c; omega

theorem bridge : Bridge (· ≤ ·) 2 (max 2)
    (exactTest id) (exactTest bits) budget :=
  ⟨compareCoord idCoord,compareCoord bitsCoord⟩

def J₂ := second (· - ·) (exactTest id) (exactTest bits)

theorem quotientInstance : Down (· ≤ ·) J₂ ∧ J₂ 2 ∧
    Within J₂ (graph Nat.log2 1) ∧ Preserves J₂ (graph Nat.log2 1) :=
  localOne (ladder 1) (universalSeed startTerm start)
    (initial_all (add := (· + ·)) Nat.add_sub_cancel) bridge _ (fits 1) (uniqueGraph 1)

end Standard
