/-
Willard 2001 (79)–(82), including the repeated-length continuation
of the displayed sequence. For each fixed index the argument is finite.
-/
import Conventions
set_option autoImplicit false
namespace Iterated
open Thinning Quotients Standard Conventions

variable {U : Type}
-- Entry k is J_{k+1}. Entry zero uses the plain quotient on J₀.
def tests (P : SetP U) (E : Nat → U → U → U → Prop) : Nat → SetP U
  | 0 => nextCut P (E 0)
  | i+1 => nextCut (tests P E i) (E (i+1))

variable {le : Rel U} {two : U} {P : SetP U} {pad : U → U}
  {B E : Nat → U → U → U → Prop} {S : Nat → Rel U}

theorem identify {k : Nat} (laws : Ladder k le two B S)
    (start : Seed le two P (B 0))
    (comparison : ∀ i, i ≤ k → Comparison le two pad (B i) (E i)) :
    ∀ i, i ≤ k → ∀ x, tests P E i x ↔ Cut P B i x := by
  intro i
  induction i with
  | zero =>
    intro h x
    obtain ⟨d,t,_⟩ := climb laws start 0 h
    exact (next_iff (P:=P) (Q:=P) two (E 0) (fun _ => Iff.rfl) x).trans
      (compareThin (comparison 0 h) start.down t d x)
  | succ i ih =>
    intro h x
    obtain ⟨d,_,_⟩ := climb laws start i (by omega)
    obtain ⟨r,t,_⟩ := climb laws start (i+1) h
    exact (next_iff two _ (ih (by omega)) x).trans
      (compareThin (comparison _ h) d t r x)

theorem general {k n : Nat} (laws : Ladder k le two B S)
    (start : Seed le two P (B 0))
    (comparison : ∀ i, i ≤ k → Comparison le two pad (B i) (E i))
    (G : Rel U) (extract : Fits le (S k) G n)
    (unique : ∀ x y z, G x y → G x z → y = z) :
    Down le (tests P E k) ∧ tests P E k two ∧
      Within (tests P E k) G ∧ Preserves (tests P E k) G := by
  have e := identify laws start comparison k (Nat.le_refl _)
  obtain ⟨d,b,w,r⟩ := supply k n laws start G extract unique
  refine ⟨fun x y h s => (e y).mpr (d _ _ ((e x).mp h) s),(e _).mpr b,?_,?_⟩
  · intro x h
    obtain ⟨y,m,v⟩ := w x ((e x).mp h)
    exact ⟨y,(e _).mpr m,v⟩
  exact fun x y h g => (e y).mpr (r _ _ ((e x).mp h) g)

def V : Nat → Nat → Nat
  | 0 => id
  | k+1 => fun x => bits (V k x)

theorem monoLog {x y : Nat} (xy : x ≤ y) : x.log2 ≤ y.log2 := by
  by_cases z : x = 0
  · subst x; have := Nat.log2_le_self 0; omega
  exact (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le z) xy)

theorem coord (k : Nat) : Coordinate k (V k) := by
  induction k with
  | zero => exact idCoord
  | succ k ih =>
    constructor
    · intro x hx
      have l := ih.low x hx
      have h := floor2 k x
      have u := monoLog l
      have r : 1 ≤ (V k x).log2 := (Nat.le_log2 (by omega)).mpr (by show 2 ≤ _; omega)
      change height (k+1) x ≤ bits (V k x)
      rw [bits,if_neg (by omega),height,Standard.h]
      omega
    · intro x
      have l := monoLog (ih.high x)
      have b : (2*height k x).log2 ≤ (height k x).log2+1 := by
        have h := floor2 k x
        have q : 2 * height k x < 2^((height k x).log2+1+1) := by
          rw [Nat.pow_succ,Nat.mul_comm 2]
          exact Nat.mul_lt_mul_of_pos_right Nat.lt_log2_self (by decide)
        exact Nat.le_of_lt_succ ((Nat.log2_lt (by omega)).mpr q)
      change bits (V k x) ≤ 2 * height (k+1) x
      rw [bits,height,Standard.h]
      split <;> omega
    · intro w r hr
      obtain ⟨s,hs,e⟩ := bitsCoord.allBelow (V k w) r hr
      obtain ⟨t,ht,b⟩ := ih.allBelow w s hs
      exact ⟨t,ht,by change bits (V k t) = r; rw [b,e]⟩

def J : Nat → SetP Nat
  | 0 => initial (· - ·)
  | k+1 => tests (initial (· - ·)) (fun i => exactTest (V i)) k

theorem indexTwo : J 2 = J₂ := rfl

-- All terms below are available in the earlier language. The
-- existential variables are bounded by the proposed result.
def old : Nat → Rel Nat
  | 0 => fun x y => mult x x y
  | k+1 => fun x y => isPower y ∧
    ∃ v, v ≤ y ∧ succRel x v ∧ ∃ d, d ≤ y ∧
      addRel (oldLog v) (oldLog v) d ∧ old k d (oldLog y)

theorem geInput (k x : Nat) : x ≤ growth k x := by
  by_cases z : x = 0
  · omega
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega)) (squareLower k x)

theorem nextBound (k x : Nat) : x+1 ≤ growth (k+1) x := by
  by_cases s : 2 ≤ x
  · exact Nat.le_trans (sqStrict s) (squareLower (k+1) x)
  by_cases z : x = 0
  · subst x; rw [growth]; exact Nat.pow_pos (by decide)
  have b : 1 ≤ (x+1).log2 := (Nat.le_log2 (by omega)).mpr (by show 2 ≤ _; omega)
  rw [growth]
  exact Nat.le_trans (show x+1 ≤ 2^1 by omega)
    (Nat.pow_le_pow_of_le (by decide : 1 < 2)
      (Nat.le_trans (by show 1 ≤ 2*(x+1).log2; omega) (geInput k _)))

theorem oldEq (k x y : Nat) : old k x y ↔ y = growth k x := by
  induction k generalizing x y with
  | zero => exact mult_iff _ _ _
  | succ k ih =>
    simp only [old,isPower,oldLog_eq,add_iff,succ_iff,ih,jump,Nat.two_mul]
    constructor
    · rintro ⟨h,v,_,rfl,d,_,rfl,e⟩
      rw [growth,Nat.two_mul,← e]; exact h
    · intro e
      have t : x+1 ≤ y := e.symm ▸ nextBound k x
      rw [growth,Nat.two_mul] at e
      have z : y.log2 = growth k ((x+1).log2+(x+1).log2) := by rw [e,Nat.log2_two_pow]
      have j := Nat.le_trans (geInput k ((x+1).log2+(x+1).log2)) (Nat.le_of_eq z.symm)
      exact ⟨by rw [z];exact e,_,t,rfl,_,Nat.le_trans j (Nat.log2_le_self y),rfl,z⟩

theorem oldFit (k : Nat) : Fits (· ≤ ·) (square k) (old k) (2*k+2) := by
  intro x w h
  obtain ⟨y,t,g⟩ := fits k _ _ h
  exact ⟨y,t,(oldEq _ _ _).mpr ((graph_iff _ _ _).mp g)⟩

theorem onQuotients (k : Nat) : Down (· ≤ ·) (J (k+1)) ∧ J (k+1) 2 ∧
    Within (J (k+1)) (old k) ∧ Preserves (J (k+1)) (old k) :=
  general (ladder k) (succSeed difference (fun u => ⟨u+1,by omega⟩))
    (fun i _ => compareCoord (coord i)) _ (oldFit k)
    (fun _ _ _ h g => ((oldEq _ _ _).mp h).trans ((oldEq _ _ _).mp g).symm)

end Iterated

namespace Iterated
open Thinning Quotients Standard Conventions

theorem monoGrowth (k : Nat) {x y : Nat} (h : x ≤ y) : growth k x ≤ growth k y := by
  induction k generalizing x y with
  | zero => exact Nat.mul_le_mul h h
  | succ k ih =>
    rw [growth,growth]
    exact Nat.pow_le_pow_of_le (by decide)
      (ih (Nat.mul_le_mul_left 2 (monoLog (by omega))))

theorem indexGrowth (k x : Nat) : growth k x ≤ growth (k+1) x := by
  induction k generalizing x with
  | zero => exact squareLower 1 x
  | succ k ih =>
    change growth (k+1) x ≤ 2^growth (k+1) (2*(x+1).log2)
    rw [growth]
    exact Nat.pow_le_pow_of_le (by decide) (ih (2*(x+1).log2))

theorem firstLevel (k x : Nat) : growth 1 x ≤ growth (k+1) x := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k ih => exact Nat.le_trans ih (indexGrowth _ _)

theorem hpBound (k x : Nat) : hp (k+1) x ≤ growth k x := by
  induction k generalizing x with
  | zero => exact hp1Bound x
  | succ k ih =>
    by_cases z : x = 0
    · simp [hp,z]
    have b := monoLog (show x ≤ x+1 by omega)
    rw [hp,if_neg z,growth]
    exact Nat.pow_le_pow_of_le (by decide) (Nat.le_trans (ih x.log2) (monoGrowth k (by omega)))

-- At 0 we use truncated predecessor for length minus one and 0^0 = 1.
def paris : Nat → Nat → Nat
  | 0, x => x
  | k+1, x => x ^ paris k x.log2

def exactPower (x d y : Nat) := (d = 0 ∧ y = 1) ∨
  (0 < d ∧ x ≤ root y d ∧ ¬x ≤ root (y-1) d)

theorem powerEq (x d y : Nat) (h : 0 < x) : exactPower x d y ↔ y = x^d := by
  by_cases z : d = 0
  · simp [exactPower,z]
  have hd : 0 < d := by omega
  have p := Nat.pow_pos (n:=d) h
  rw [exactPower,root_spec _ _ _ hd,root_spec _ _ _ hd]
  omega

-- At x=0 use the external constant, either 0 or 1. At x=1 the
-- value is 1. For the other inputs a recursive witness fits below y.
def parisGraph : Nat → Rel Nat
  | 0, x, y => y = x
  | k+1, x, y => (x = 0 ∧ y = paris (k+1) 0) ∨ (x = 1 ∧ y = 1) ∨
    (2 ≤ x ∧ ∃ d, d ≤ y ∧ parisGraph k (oldLog x) d ∧ exactPower x d y)

theorem smallZero (k : Nat) : paris k 0 ≤ 1 := by
  cases k with
  | zero => exact Nat.zero_le _
  | succ k =>
    rw [paris]
    cases paris k (Nat.log2 0) <;> simp

theorem atOne (k : Nat) : paris k 1 = 1 := by
  cases k <;> simp [paris]

theorem parisEq (k x y : Nat) : parisGraph k x y ↔ y = paris k x := by
  induction k generalizing x y with
  | zero => exact Iff.rfl
  | succ k ih =>
    by_cases z : x = 0
    · subst x; simp only [parisGraph]; simp
    by_cases e : x = 1
    · subst x; simp only [parisGraph]; simp [atOne]
    have l : 2 ≤ x := by omega
    simp only [parisGraph,oldLog_eq,z,e,false_and,false_or,l,true_and,ih,
      powerEq x _ y (by omega)]
    constructor
    · rintro ⟨_,_,rfl,eq⟩; rw [paris]; exact eq
    · intro eq
      rw [paris] at eq
      exact ⟨_,Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
        (Nat.le_trans (Nat.pow_le_pow_left l _) (Nat.le_of_eq eq.symm)),rfl,eq⟩

theorem parisPos (k x : Nat) (p : 0 < x) : 0 < paris k x := by
  cases k with
  | zero => exact p
  | succ _ => rw [paris]; exact Nat.pow_pos p

theorem parisMono (k : Nat) {x y : Nat} (p : 0 < x) (s : x ≤ y) :
    paris k x ≤ paris k y := by
  induction k generalizing x y with
  | zero => exact s
  | succ k ih =>
    by_cases t : x = 1
    · subst x; rw [atOne]; exact parisPos _ _ (by omega)
    have x2 : 1 ≤ x.log2 := (Nat.le_log2 (by omega)).mpr (by show 2 ≤ x; omega)
    rw [paris,paris]
    exact Nat.le_trans (Nat.pow_le_pow_left s _)
      (Nat.pow_le_pow_of_le (by omega) (ih x2 (monoLog s)))

-- A sufficient one-step estimate, saving a factor of 2(x+1)
-- for the next level. The power printed here is in ordinary PA.
theorem stepParis (x d m t : Nat) (h : x+1 ≤ 2^(m+1))
    (b : 1 + (m+1)*(d+1) ≤ t) : 2*(x+1) * x^d ≤ 2^t := by
  have a := Nat.le_trans (Nat.le_succ x) h
  have u := Nat.mul_le_mul (Nat.mul_le_mul_left 2 h) (Nat.pow_le_pow_left a d)
  rw [← Nat.pow_mul,Nat.mul_assoc 2 (2^(m+1)),← Nat.pow_add] at u
  have eq : 2*2^(m+1+(m+1)*d) = 2^(1+(m+1)*(d+1)) := by
    rw [Nat.mul_add,Nat.mul_one,Nat.add_comm ((m+1)*d) (m+1),Nat.pow_add 2 1]
  rw [eq] at u
  exact Nat.le_trans u (Nat.pow_le_pow_of_le (by decide) b)

theorem firstParis (x : Nat) (p : 0 < x) : 2*(x+1)*paris 1 x ≤ growth 1 x := by
  by_cases a : x < 4
  · have l1 : Nat.log2 1 = 0 := @Nat.log2_two_pow 0
    have l2 : Nat.log2 2 = 1 := @Nat.log2_two_pow 1
    have l4 : Nat.log2 4 = 2 := @Nat.log2_two_pow 2
    have l3 : Nat.log2 3 = 1 := by
      have l := monoLog (by decide : 2 ≤ 3)
      have u : Nat.log2 3 < 2 := (Nat.log2_lt (by decide)).mpr (by decide)
      omega
    rw [growth,growth,paris,paris]
    rcases (show x = 1 ∨ x = 2 ∨ x = 3 by omega) with rfl|rfl|rfl <;>
      simp [l1,l2,l3,l4]
  have l : 2 ≤ x.log2 := (Nat.le_log2 (by omega)).mpr (by show 4 ≤ x; omega)
  have p := monoLog (show x ≤ x+1 by omega)
  have q := Nat.mul_le_mul (show x.log2 + 2 ≤ 2*(x+1).log2 by omega)
    (show x.log2 + 1 ≤ 2*(x+1).log2 by omega)
  rw [Nat.add_mul x.log2 2,Nat.mul_add x.log2] at q
  rw [growth,growth,paris,paris]
  apply stepParis x _ x.log2 _ Nat.lt_log2_self
  rw [Nat.add_mul x.log2 1,Nat.mul_add x.log2]; omega

theorem parisBudget (k x : Nat) (p : 0 < x) :
    2*(x+1)*paris (k+1) x ≤ growth (k+1) x := by
  induction k generalizing x with
  | zero => exact firstParis x p
  | succ k ih =>
    by_cases z : x = 1
    · subst x
      have a := firstParis 1 (by decide)
      rw [atOne] at a
      rw [atOne]; exact Nat.le_trans a (firstLevel (k+1) 1)
    have h : 1 ≤ x.log2 := (Nat.le_log2 (by omega)).mpr (by show 2 ≤ x; omega)
    have a := monoLog (show x ≤ x+1 by omega)
    have e : x.log2 ≤ 2*(x+1).log2 := by omega
    let d := paris (k+1) x.log2
    have pd : 1 ≤ d := parisPos _ _ h
    have b : 2*(2*(x+1).log2+1)*d ≤ growth (k+1) (2*(x+1).log2) :=
      Nat.le_trans (Nat.mul_le_mul_left _ (parisMono (k+1) h e)) (ih _ (by omega))
    have q := Nat.mul_le_mul_right d (show 2*(x.log2+1)+1 ≤ 2*(2*(x+1).log2+1) by omega)
    have r := Nat.mul_le_mul_left (x.log2+1) pd
    rw [Nat.add_mul,Nat.mul_assoc] at q
    rw [paris,growth]
    apply stepParis x d x.log2 _ Nat.lt_log2_self
    rw [Nat.mul_add (x.log2+1) d]; omega

theorem parisBound (k x : Nat) : paris k x ≤ growth k x := by
  cases k with
  | zero => exact geInput _ _
  | succ k =>
    by_cases z : x = 0
    · subst x
      rw [growth]
      exact Nat.le_trans (smallZero _) (Nat.pow_pos (by decide))
    exact Nat.le_trans (Nat.le_mul_of_pos_left _ (by omega : 0 < 2*(x+1)))
      (parisBudget k x (by omega))

-- At each index the following transfers use only the universal
-- bounded-matrix extraction facts with w as bound.
theorem bothLevels (k : Nat) : Within (J (k+1)) (hpGraph (k+1)) ∧
    Within (J (k+1)) (parisGraph k) := by
  obtain ⟨d,_,t,_⟩ := onQuotients k
  constructor
  · apply smaller d t
    intro x w h
    rw [(oldEq _ _ _).mp h]
    exact ⟨_,hpBound k x,(hp_iff _ _ _).mpr rfl⟩
  · apply smaller d t
    intro x w h
    rw [(oldEq _ _ _).mp h]
    exact ⟨_,parisBound k x,(parisEq _ _ _).mpr rfl⟩

theorem equation85 (k : Nat) : Within (J (k+2)) (hpGraph 2) ∧
    Within (J (k+2)) wpGraph := by
  obtain ⟨d,_,t,_⟩ := onQuotients (k+1)
  have low : Within (J (k+2)) oldGraph := by
    apply smaller d t
    intro x w h
    rw [(oldEq _ _ _).mp h]
    exact ⟨_,firstLevel k x,(oldGraph_iff _ _).mpr ((graph_iff _ _ _).mpr rfl)⟩
  exact ⟨smaller d low hpRoom,smaller d low wpRoom⟩

end Iterated

namespace Iterated
open Thinning Quotients Standard Conventions

theorem zeroDouble {U : Type} {sub : U → U → U} {le : Rel U}
    {one two : U} {pad : U → U} {B : U → U → U → Prop}
    (a : Difference le one two pad sub B) (succ : ∀ u, ∃ v, sub v u = one)
    (R : Rel U) (obtainDouble : ∀ x w, pad x = sub w (pad x) → ∃ y, le y w ∧ R x y) :
    Within (initial sub) R := by
  have s := succSeed a succ
  intro x hx
  have t : initial sub (pad x) := by
    rcases a.padded x with e|e
    · exact e.symm ▸ hx
    exact e.symm ▸ s.base
  obtain ⟨w,hw⟩ := t (pad x)
  have j : initial sub w := by
    intro p
    obtain ⟨v,hv⟩ := t p
    obtain ⟨r,hr⟩ := t v
    exact ⟨r,a.shift x w p v r hw hv hr⟩
  obtain ⟨y,ly,g⟩ := obtainDouble x w hw
  exact ⟨y,s.down _ _ j ly,g⟩

theorem initialLevel : Within (J 0) (hpGraph 0) := by
  apply zeroDouble difference (fun u => ⟨u+1,by omega⟩)
  intro x w h
  exact ⟨2*x,by omega,(hp_iff _ _ _).mpr rfl⟩

theorem closedArithmetic (k : Nat) :
    Preserves (J (k+1)) succRel ∧ BinaryWithin (J (k+1)) addRel ∧
    BinaryWithin (J (k+1)) mult := by
  obtain ⟨d,b,w,_⟩ := onQuotients k
  apply arithmetic d b w top_cases
  intro x u z g
  exact roomFor k _ _ _ ((graph_iff _ _ _).mpr ((oldEq _ _ _).mp g))

theorem allNumerals (k n : Nat) : J (k+1) n :=
  numerals (onQuotients k).1 (onQuotients k).2.1 (closedArithmetic k).1 id
    (by decide) (fun i => (succ_iff i _).mpr rfl) n

end Iterated
