/-
Lean 4.16, Std only. The first part is a uniform first-order argument.
Nat indices and recursion on them stand for finite proof templates.
The object domain U is arbitrary. In particular it need not support
induction, multiplication, exponentiation, or a total growth function.
-/
import Std
set_option autoImplicit false
namespace Thinning

variable {U : Type}
abbrev SetP (U : Type) := U → Prop
abbrev Rel (U : Type) := U → U → Prop

def Down (le : Rel U) (P : SetP U) :=
  ∀ x y, P x → le y x → P y

def Within (P : SetP U) (G : Rel U) :=
  ∀ x, P x → ∃ y, P y ∧ G x y

def Preserves (P : SetP U) (G : Rel U) :=
  ∀ x y, P x → G x y → P y

def Thin (P : SetP U) (B : U → U → U → Prop) : SetP U :=
  fun x => P x ∧ ∀ u, P u → ∃ z, P z ∧ B x u z

-- Reading in the standard model: B x u z says h(x)h(u) ≤ h(z),
-- and S x t says h(t) = h(x)². The only extraction is bounded by w.
structure Laws (le : Rel U) (B : U → U → U → Prop) (S : Rel U) : Prop where
  weaken : ∀ x y u z, le y x → B x u z → B y u z
  trim : ∀ x w, B x x w → ∃ t, le t w ∧ S x t
  compose : ∀ x t u v w, S x t → B x u v → B x v w → B t u w

theorem step {le : Rel U} {B : U → U → U → Prop} {S : Rel U}
    {P : SetP U} {two : U} (laws : Laws le B S)
    (down : Down le P) (base : P two)
    (seed : Within P (B two)) :
    Down le (Thin P B) ∧ Thin P B two ∧ Within (Thin P B) S := by
  refine ⟨?_, ⟨base, seed⟩, ?_⟩
  · intro x y hx hy
    refine ⟨down x y hx.1 hy, ?_⟩
    intro u hu
    obtain ⟨z,hz,b⟩ := hx.2 u hu
    exact ⟨z,hz,laws.weaken x y u z hy b⟩
  · intro x hx
    obtain ⟨w,hw,b⟩ := hx.2 x hx.1
    obtain ⟨t,ht,s⟩ := laws.trim x w b
    refine ⟨t, ⟨down w t hw ht, ?_⟩, s⟩
    intro u hu
    obtain ⟨v,hv,b₁⟩ := hx.2 u hu
    obtain ⟨r,hr,b₂⟩ := hx.2 v hv
    exact ⟨r,hr,laws.compose x t u v r s b₁ b₂⟩

def Chain (S : Rel U) : Nat → Rel U
  | 0 => fun x y => x = y
  | n+1 => fun x y => ∃ v, S x v ∧ Chain S n v y

theorem chainWithin {P : SetP U} {S : Rel U} (s : Within P S) (n : Nat) :
    Within P (Chain S n) := by
  induction n with
  | zero => exact fun x hx => ⟨x,hx,rfl⟩
  | succ n ih =>
    intro x hx
    obtain ⟨v,hv,a⟩ := s x hx
    obtain ⟨w,hw,b⟩ := ih v hv
    exact ⟨w,hw,v,a,b⟩

def Cut (P : SetP U) (B : Nat → U → U → U → Prop) : Nat → SetP U
  | 0 => Thin P (B 0)
  | k+1 => Thin (Cut P B k) (B (k+1))

structure Seed (le : Rel U) (two : U) (P : SetP U) (B : U → U → U → Prop) : Prop where
  down : Down le P
  base : P two
  start : Within P (B two)

-- With addition we may start from the entire universe.
theorem universalSeed {le : Rel U} {two : U} {B : U → U → U → Prop}
    (double : U → U) (start : ∀ x, B two x (double x)) :
    Seed le two (fun _ => True) B :=
  ⟨fun _ _ _ _ => trivial,trivial,fun x _ => ⟨double x,trivial,start x⟩⟩

structure Ladder (limit : Nat) (le : Rel U) (two : U)
    (B : Nat → U → U → U → Prop) (S : Nat → Rel U) : Prop where
  laws : ∀ k, k ≤ limit → Laws le (B k) (S k)
  lift : ∀ k, k < limit → ∀ x v w, S k x v → S k v w → B (k+1) two x w

theorem climb {le : Rel U} {two : U} {P : SetP U}
    {B : Nat → U → U → U → Prop} {S : Nat → Rel U}
    {limit : Nat} (a : Ladder limit le two B S)
    (seed : Seed le two P (B 0)) (k : Nat) (hk : k ≤ limit) :
    Down le (Cut P B k) ∧ Cut P B k two ∧ Within (Cut P B k) (S k) := by
  induction k with
  | zero =>
    exact step (a.laws 0 hk) seed.down seed.base seed.start
  | succ k ih =>
    have prev := ih (Nat.le_of_succ_le hk)
    apply step (a.laws (k+1) hk) prev.1 prev.2.1
    intro x hx
    obtain ⟨v,hv,s⟩ := prev.2.2 x hx
    obtain ⟨w,hw,t⟩ := prev.2.2 v hv
    exact ⟨w,hw,a.lift k hk x v w s t⟩

-- Each fixed chain length unrolls into a finite block of universal
-- premises. The final existential quantifier is bounded by w.
def Fits (le S G : Rel U) (n : Nat) : Prop :=
  ∀ x w, Chain S n x w → ∃ y, le y w ∧ G x y

theorem supply {le : Rel U} {two : U} {P : SetP U}
    {B : Nat → U → U → U → Prop} {S : Nat → Rel U}
    (k n : Nat) (a : Ladder k le two B S)
    (seed : Seed le two P (B 0)) (G : Rel U)
    (bound : Fits le (S k) G n)
    (uniq : ∀ x y z, G x y → G x z → y = z) :
    Down le (Cut P B k) ∧ Cut P B k two ∧ Within (Cut P B k) G ∧
    Preserves (Cut P B k) G := by
  obtain ⟨d,b,h⟩ := climb a seed k (Nat.le_refl k)
  have total : Within (Cut P B k) G := by
    intro x hx
    obtain ⟨w,hw,s⟩ := chainWithin h n x hx
    obtain ⟨y,hy,g⟩ := bound x w s
    exact ⟨y,d w y hw hy,g⟩
  refine ⟨d,b,total,?_⟩
  intro x y hx g
  obtain ⟨z,hz,q⟩ := total x hx
  exact (uniq x z y q g) ▸ hz

end Thinning

-- Arithmetic checks in the standard model. This part may use ordinary
-- induction. None of that induction is assumed by the preceding argument.
namespace Standard
open Thinning

def h (x : Nat) := max 2 x.log2

def height : Nat → Nat → Nat
  | 0, x => max 2 x
  | k+1, x => h (height k x)

def budget (k x u z : Nat) := height k x * height k u ≤ height k z
def square (k x z : Nat) := height k z = height k x * height k x
def startTerm (x : Nat) := 2 * max 2 x

theorem floor2 (k x : Nat) : 2 ≤ height k x := by
  cases k <;> exact Nat.le_max_left _ _

theorem htTwo (k : Nat) : height k 2 = 2 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [height,ih,h]; have := Nat.log2_le_self 2; omega

theorem htMono (k : Nat) {x y : Nat} (xy : x ≤ y) : height k x ≤ height k y := by
  induction k with
  | zero => simp only [height]; omega
  | succ k ih =>
    have a := floor2 k x
    have b := floor2 k y
    have e := (Nat.le_log2 (n := height k y) (by omega)).2
      (Nat.le_trans (Nat.log2_self_le (n := height k x) (by omega)) ih)
    simp only [height,h]
    omega

theorem realizes (k r : Nat) (hr : 2 ≤ r) : ∃ t, height k t = r := by
  induction k generalizing r with
  | zero => exact ⟨r,Nat.max_eq_right hr⟩
  | succ k ih =>
    obtain ⟨t,ht⟩ := ih (2^r) (by have := Nat.lt_two_pow_self (n := r); omega)
    exact ⟨t,by rw [height,ht,h,Nat.log2_two_pow,Nat.max_eq_right hr]⟩

theorem rawLaws (k : Nat) : Laws (· ≤ ·) (budget k) (square k) := by
  constructor
  · intro x y u z hy b
    exact Nat.le_trans (Nat.mul_le_mul_right _ (htMono k hy)) b
  · intro x w b
    unfold budget at b
    obtain ⟨t,ht⟩ := realizes k (height k x * height k x)
      (Nat.le_trans (by decide : 2 ≤ 2*2) (Nat.mul_le_mul (floor2 k x) (floor2 k x)))
    by_cases tw : t ≤ w
    · exact ⟨t,tw,ht⟩
    · have := htMono k (show w ≤ t by omega)
      exact ⟨w,Nat.le_refl w,by unfold square; omega⟩
  · intro x t u v w s a b
    unfold square at s
    unfold budget at *
    rw [s,Nat.mul_assoc]
    exact Nat.le_trans (Nat.mul_le_mul_left _ a) b

theorem liftHeight {t : Nat} (ht : 2 ≤ t) :
    2 * h t ≤ h ((t*t)*(t*t)) := by
  have t2 : 2 ^ h t ≤ t*t := by
    unfold h
    by_cases b : t.log2 ≤ 2
    · rw [Nat.max_eq_left b]
      exact Nat.mul_le_mul ht ht
    · rw [Nat.max_eq_right (by omega)]
      exact Nat.le_trans (Nat.log2_self_le (by omega)) (Nat.le_mul_of_pos_right _ (by omega))
  have a : 2 ^ (2 * h t) ≤ (t*t)*(t*t) := by
    rw [Nat.two_mul,Nat.pow_add]
    exact Nat.mul_le_mul t2 t2
  have b := Nat.le_trans (Nat.pow_pos (by decide : 0 < 2)) a
  exact Nat.le_trans ((Nat.le_log2 (Nat.ne_of_gt b)).2 a) (Nat.le_max_right _ _)

theorem start (x : Nat) : budget 0 2 x (startTerm x) := by
  rw [budget,htTwo,height,height]
  exact Nat.le_max_right _ _

theorem ladder (k : Nat) : Ladder k (· ≤ ·) 2 budget square := by
  refine ⟨fun i _ => rawLaws i,?_⟩
  intro k _ x v w s t
  unfold square at s t
  rw [budget,htTwo,height,height,t,s]
  exact liftHeight (floor2 k x)

-- The LFCS multiplication graph (9), using ordinary
-- natural division on a strictly positive denominator.
def mult (x y z : Nat) :=
  ((x = 0 ∨ y = 0) → z = 0) ∧
  ((x ≠ 0 ∧ y ≠ 0) → z / x = y ∧ (z-1) / x < y)

theorem mult_iff (x y z : Nat) : mult x y z ↔ z = x*y := by
  by_cases a : x = 0
  · simp [a,mult]
  by_cases b : y = 0
  · simp [b,mult]
  have pos : 0 < x := by omega
  have p : 0 < y*x := Nat.mul_pos (by omega) pos
  simp only [mult,a,b,not_false_eq_true,true_and,false_or,false_implies,
    and_self,true_implies,Nat.mul_comm x y]
  constructor
  · intro c
    obtain ⟨e,f⟩ := c ⟨a,b⟩
    have a₁ := (Nat.le_div_iff_mul_le pos).mp (Nat.le_of_eq e.symm)
    have a₂ := (Nat.div_lt_iff_lt_mul pos).mp f
    omega
  · intro e
    subst z
    intro _
    exact ⟨Nat.mul_div_cancel _ pos,(Nat.div_lt_iff_lt_mul pos).mpr (by omega)⟩

theorem budget_iff (k x u z : Nat) : budget k x u z ↔
    ∃ r, r ≤ height k z ∧ mult (height k x) (height k u) r := by
  simp [mult_iff, budget]

def graph (log : Nat → Nat) : Nat → Nat → Nat → Prop
  | 0, x, y => mult x x y
  | k+1, x, y =>
      (y = 1 ∨ (2 ≤ y ∧ log (y-1) < log y)) ∧
      graph log k (2 * log (x+1)) (log y)

def growth : Nat → Nat → Nat
  | 0, x => x*x
  | k+1, x => 2 ^ growth k (2 * (x+1).log2)

theorem jump (y : Nat) :
    (y = 1 ∨ (2 ≤ y ∧ (y-1).log2 < y.log2)) ↔ y = 2 ^ y.log2 := by
  constructor
  · rintro (rfl | ⟨a,b⟩)
    · have l : Nat.log2 1 < 1 := (Nat.log2_lt (by decide)).2 (by decide)
      rw [show Nat.log2 1 = 0 by omega]
    · have := (Nat.log2_lt (show y-1 ≠ 0 by omega)).1 b
      have := Nat.log2_self_le (n:=y) (by omega)
      omega
  · intro e
    have := Nat.pow_pos (n:=y.log2) (by decide : 0 < 2)
    by_cases b : y = 1
    · exact .inl b
    · exact .inr ⟨by omega, (Nat.log2_lt (by omega)).2 (by omega)⟩

theorem graph_iff (k x y : Nat) :
    graph Nat.log2 k x y ↔ y = growth k x := by
  induction k generalizing x y with
  | zero => exact mult_iff x x y
  | succ k ih =>
    rw [graph,growth,jump,ih]
    constructor
    · rintro ⟨e,f⟩
      exact e.trans (congrArg (fun n : Nat => 2^n) f)
    · intro e
      rw [e,Nat.log2_two_pow]
      exact ⟨rfl,rfl⟩

theorem slide (k x : Nat) : height (k+1) x = height k (height 1 x) := by
  induction k with
  | zero =>
    change height 1 x = max 2 (height 1 x)
    exact (Nat.max_eq_right (floor2 1 x)).symm
  | succ k ih => exact congrArg h ih

theorem dropMax (k x : Nat) : height k (max 2 x) = height k x := by
  induction k with
  | zero => simp only [height]; omega
  | succ k ih => exact congrArg h ih

theorem logStep {a b : Nat} (ha : 2 ≤ a) (_hb : 2 ≤ b) (e : a ≤ 2*b) :
    h a ≤ 2*h b := by
  have u : a < 2 ^ (b.log2+1+1) := by
    rw [Nat.pow_succ, Nat.mul_comm]
    exact Nat.lt_of_le_of_lt e (Nat.mul_lt_mul_of_pos_left Nat.lt_log2_self (by decide))
  have := (Nat.log2_lt (n:=a) (by omega)).2 u
  unfold h
  omega

theorem htDouble (k x : Nat) : height k (2*x) ≤ 2*height k x := by
  induction k with
  | zero => simp only [height]; omega
  | succ k ih => exact logStep (floor2 k _) (floor2 k _) ih

theorem htPow (k q : Nat) : height (k+1) (2^q) = height k q := by
  rw [slide]
  have top : height 1 (2^q) = max 2 q := by
    by_cases a : q = 0
    · subst q
      simp only [height,h,Nat.pow_zero,show max 2 1 = 2 by decide]
      have := Nat.log2_le_self 2
      omega
    · have e : 2 ≤ 2^q := Nat.pow_le_pow_of_le (by decide : 1 < 2) (show 1 ≤ q by omega)
      simp only [height,h,Nat.max_eq_right e,Nat.log2_two_pow]
  rw [top,dropMax]

def sqs : Nat → Nat → Nat
  | 0, t => t
  | n+1, t => sqs n (t*t)

theorem sqsMono (n : Nat) {a b : Nat} (ab : a ≤ b) :
    sqs n a ≤ sqs n b := by
  induction n generalizing a b with
  | zero => exact ab
  | succ n ih => exact ih (Nat.mul_le_mul ab ab)

theorem sqsStrict (n : Nat) {a b : Nat} (ab : a < b) :
    sqs n a < sqs n b := by
  induction n generalizing a b with
  | zero => exact ab
  | succ n ih =>
    apply ih
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt ab))
      (Nat.mul_lt_mul_of_pos_right ab (by omega))

theorem sqStrict {a : Nat} (ha : 2 ≤ a) : a < a*a := by
  have := Nat.mul_lt_mul_of_pos_left (show 1 < a by omega) (show 0 < a by omega)
  omega

theorem inputBound (k x : Nat) :
    height k (2*(x+1).log2) ≤ sqs 2 (height (k+1) x) := by
  have l : (x+1).log2 ≤ 2*height 1 x := by
    have b : x+1 < 2 ^ ((max 2 x).log2+1+1) := by
      rw [Nat.pow_succ]
      have := Nat.lt_log2_self (n:=max 2 x)
      omega
    have := (Nat.log2_lt (n:=x+1) (by omega)).2 b
    simp only [height,h]
    omega
  have a := htMono k l
  have b := htDouble k (height 1 x)
  have c := htDouble k (x+1).log2
  rw [slide]
  generalize ht : height k (height 1 x) = t at *
  have ht2 := floor2 k (height 1 x)
  have u : 2*t ≤ t*t := Nat.mul_le_mul_right t (by omega)
  have v : 2*(t*t) ≤ (t*t)*(t*t) := Nat.mul_le_mul_right _ (by omega)
  simp only [sqs]
  omega

theorem growthBound (k x : Nat) :
    height k (growth k x) ≤ sqs (2*k+1) (height k x) := by
  induction k generalizing x with
  | zero =>
    change max 2 (x*x) ≤ max 2 x * max 2 x
    have a := Nat.le_max_right 2 x
    have b := Nat.le_max_left 2 x
    have := Nat.mul_le_mul a a
    have := Nat.mul_le_mul b b
    omega
  | succ k ih =>
    rw [growth,htPow,show 2*(k+1)+1 = 2*k+1+2 by omega]
    exact Nat.le_trans (ih _) (sqsMono (2*k+1) (inputBound k x))

theorem chainValue (k n x w : Nat) (a : Chain (square k) n x w) :
    height k w = sqs n (height k x) := by
  induction n generalizing x with
  | zero => rw [show x = w from a]; rfl
  | succ n ih =>
    obtain ⟨v,hv,b⟩ := a
    rw [ih v b,show height k v = _ from hv]
    rfl

theorem fits (k : Nat) : Fits (· ≤ ·) (square k) (graph Nat.log2 k) (2*k+2) := by
  intro x w hw
  refine ⟨growth k x,?_,(graph_iff _ _ _).2 rfl⟩
  have c := chainValue k _ x w hw
  have b := Nat.lt_of_le_of_lt (growthBound k x)
    (sqsStrict (2*k+1) (sqStrict (floor2 k x)))
  change height k w = sqs (2*k+1) (height k x * height k x) at c
  exact Nat.le_of_not_le (fun h => (Nat.not_le_of_lt b) (c ▸ htMono k h))

theorem uniqueGraph (k x y z : Nat) (a : graph Nat.log2 k x y)
    (b : graph Nat.log2 k x z) : y = z :=
  ((graph_iff k x y).1 a).trans ((graph_iff k x z).1 b).symm

theorem squareLower (k x : Nat) : x*x ≤ growth k x := by
  induction k generalizing x with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [growth]
    by_cases z : x = 0
    · subst x; simp
    have hl : 1 ≤ (x+1).log2 :=
      (Nat.le_log2 (by omega)).2 (by show 2 ≤ x+1; omega)
    have a : x ≤ 2^(2*(x+1).log2) :=
      Nat.le_trans (Nat.le_trans
        (show x ≤ x+1 by omega) (Nat.le_of_lt (Nat.lt_log2_self (n:=x+1)))) (Nat.pow_le_pow_of_le (by decide) (by omega))
    have u := ih (2*(x+1).log2)
    have v := Nat.mul_le_mul_right (2*(x+1).log2) (show 2 ≤ 2*(x+1).log2 by omega)
    refine Nat.le_trans (Nat.mul_le_mul a a) ?_
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_of_le (by decide) (by omega)

theorem standardInstance (k : Nat) :
    Down (· ≤ ·) (Cut (fun _ => True) budget k) ∧ Cut (fun _ => True) budget k 2 ∧
    Within (Cut (fun _ => True) budget k) (graph Nat.log2 k) ∧
    Preserves (Cut (fun _ => True) budget k) (graph Nat.log2 k) :=
  supply k (2*k+2) (ladder k) (universalSeed startTerm start) _ (fits k) (uniqueGraph k)

end Standard

namespace Thinning
variable {U : Type}

-- Comparison with the exact quotient tests in Willard (2001), (80)-(81).
-- E x u z tests an exact quotient. The three successive B relations
-- provide slack for the rounding convention and the smallest arguments.
structure Comparison (le : Rel U) (two : U) (pad : U → U)
    (B E : U → U → U → Prop) : Prop where
  cases : ∀ x, le x two ∨ le two x
  padded : ∀ u, pad u = u ∨ pad u = two
  toBudget : ∀ x u z w, le two x → E x (pad u) z → B two z w → B x u w
  toExact : ∀ x u z v w, B x u z → B two z v → B two v w →
    ∃ t, le t w ∧ E x u t

theorem compareThin {le : Rel U} {two : U} {pad : U → U}
    {B E : U → U → U → Prop} {P : SetP U}
    (a : Comparison le two pad B E) (d : Down le P)
    (b : Thin P B two) (small : Down le (Thin P B)) (x : U) :
    Thin P E x ↔ Thin P B x := by
  constructor
  · intro hx
    rcases a.cases x with low | high
    · exact small two x b low
    refine ⟨hx.1, ?_⟩
    intro u hu
    have p : P (pad u) := by
      rcases a.padded u with e|e
      · exact e.symm ▸ hu
      · exact e.symm ▸ b.1
    obtain ⟨z,hz,e⟩ := hx.2 (pad u) p
    obtain ⟨w,hw,f⟩ := b.2 z hz
    exact ⟨w,hw,a.toBudget x u z w high e f⟩
  · intro hx
    refine ⟨hx.1,?_⟩
    intro u hu
    obtain ⟨z,hz,e⟩ := hx.2 u hu
    obtain ⟨v,hv,f⟩ := b.2 z hz
    obtain ⟨w,hw,g⟩ := b.2 v hv
    obtain ⟨t,ht,q⟩ := a.toExact x u z v w e f g
    exact ⟨t,d w t hw ht,q⟩

-- Conditional lifting of bounded certificate constructions. The hypothesis
-- about R is a separate arithmetic obligation for each proposed application.
theorem transfer {le G : Rel U} {P : SetP U} (d : Down le P)
    (g : Within P G) (n : Nat) (A : SetP U) (R : Rel U)
    (bound : ∀ p w, A p → Chain G n p w → ∃ q, le q w ∧ R p q) :
    ∀ p, P p → A p → ∃ q, P q ∧ R p q := by
  intro p hp ap
  obtain ⟨w,hw,c⟩ := chainWithin g n _ hp
  obtain ⟨q,hq,r⟩ := bound p w ap c
  exact ⟨q,d w q hw hq,r⟩

end Thinning
