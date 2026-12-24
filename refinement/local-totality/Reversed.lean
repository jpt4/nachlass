/-
A test of bare regularity. The ordering changes above a threshold.
Multiplication as defined by (9) stays exact. The structure need
not satisfy a universal non-growth law for division in this order.
-/
import FixedBasis
import FiniteFragment
set_option autoImplicit false
namespace Reversed
open Thinning

-- The first c numbers have their old order. The rest come after
-- all of them and are in reverse order.
def le (c x y : Nat) := (x < c ∧ x ≤ y) ∨ (c ≤ x ∧ c ≤ y ∧ y ≤ x)
def lt (c x y : Nat) := le c x y ∧ x ≠ y

theorem linear (c : Nat) :
    (∀ x, le c x x) ∧ (∀ x y, le c x y ∨ le c y x) ∧
    (∀ x y, le c x y → le c y x → x = y) ∧
    (∀ x y z, le c x y → le c y z → le c x z) := by
  unfold le
  refine ⟨?_,?_,?_,?_⟩ <;> intros <;> omega

theorem below {c y : Nat} (h : y < c) (x : Nat) : le c x y ↔ x ≤ y := by
  unfold le
  omega

def sub (c x y : Nat) := if x < c then x-y else 0
def div (c z x : Nat) :=
  if x = 0 then z else if z < c ∨ x * (z/x) = z then z/x else 0
def M (c x y z : Nat) :=
  ((x = 0 ∨ y = 0) → z = 0) ∧
  ((x ≠ 0 ∧ y ≠ 0) → div c z x = y ∧ lt c (div c (sub c z 1) x) y)

theorem exact (c x y z : Nat) (hc : 2 ≤ c) : M c x y z ↔ z = x*y := by
  by_cases a : x = 0
  · simp [a,M]
  by_cases b : y = 0
  · simp [b,M]
  simp [M,a,b]
  by_cases small : z < c
  · have h : z-1 < c := by omega
    have u := Nat.div_le_self (z-1) x
    have comp : lt c ((z-1)/x) y ↔ (z-1)/x < y := by
      unfold lt le; omega
    rw [div,if_neg a,if_pos (Or.inl small),sub,if_pos small,div,if_neg a,
      if_pos (Or.inl h),comp,← Standard.mult_iff]
    simp [Standard.mult,a,b]
  · have s : div c (sub c z 1) x = 0 := by simp [sub,small,div,a]
    have t : lt c 0 y := by unfold lt le; omega
    rw [s,div,if_neg a,and_iff_left t]
    constructor
    · intro e
      split at e
      · rename_i j
        rw [← e]
        exact (j.resolve_left small).symm
      omega
    · intro e
      have eq : z/x = y := by rw [e,Nat.mul_comm,Nat.mul_div_cancel _ (by omega)]
      rw [eq,if_pos (Or.inr e.symm)]

-- Every nonempty subset has a greatest element, even one defined
-- externally in this ordinary structure. In a PA model the same
-- reasoning applies to each definable subset, with parameters.
theorem greatest (c : Nat) (P : SetP Nat) (a : ∃ x, P x) :
    ∃ t, P t ∧ ∀ x, P x → le c x t := by
  by_cases hi : ∃ t, P t ∧ c ≤ t
  · obtain ⟨t,⟨p,h⟩,l⟩ := FixedBasis.leastWitness hi
    refine ⟨t,p,?_⟩
    intro x u
    by_cases g : c ≤ x
    · exact Or.inr ⟨g,h,l x ⟨u,g⟩⟩
    exact Or.inl ⟨by omega,by omega⟩
  have low : ∀ x, P x → x < c := fun x b =>
    Nat.lt_of_not_le (fun e => hi ⟨x,b,e⟩)
  have aux : ∃ i, ∃ x, P x ∧ i = c-x := by
    obtain ⟨x,h⟩ := a
    exact ⟨c-x,x,h,rfl⟩
  obtain ⟨_,⟨t,p,rfl⟩,l⟩ := FixedBasis.leastWitness aux
  refine ⟨t,p,?_⟩
  intro x u
  have := l (c-x) ⟨x,u,rfl⟩
  have e := low t p
  have f := low x u
  exact Or.inl ⟨f,by omega⟩

theorem noIncrease (c : Nat) (P : SetP Nat) (a : P 2)
    (progress : ∀ x, P x → le c 2 x → ∃ y, P y ∧ lt c x y) : False := by
  obtain ⟨t,p,h⟩ := greatest c P ⟨2,a⟩
  obtain ⟨y,u,r,s⟩ := progress t p (h 2 a)
  exact s ((linear c).2.2.1 t y r (h y u))

-- A finite calculation can be protected by putting the threshold
-- above every intermediate value, including values in bounds.
inductive Op where
  | fixed (f : Nat → Nat → Nat)
  | minus | quotient | maximum

def Op.std : Op → Nat → Nat → Nat
  | .fixed f => f
  | .minus => (· - ·)
  | .quotient => fun x y => if y = 0 then x else x/y
  | .maximum => max

def Op.actual (c : Nat) : Op → Nat → Nat → Nat
  | .fixed f => f
  | .minus => sub c
  | .quotient => div c
  | .maximum => fun x y => if x < c then max x y else if y < c then x else min x y

theorem Op.same (o : Op) {c x y : Nat} (h : x < c) (_u : y < c) :
    o.actual c x y = o.std x y := by
  cases o <;> simp [actual,std,sub,div,h]

open Fragment (Env push peak peak_le zero)
inductive Term where
  | const (x : Nat)
  | var (i : Nat)
  | op (f : Op) (a b : Term)

def Term.val (o : Op → Nat → Nat → Nat) (e : Env) : Term → Nat
  | .const x => x
  | .var i => e i
  | .op f a b => o f (a.val o e) (b.val o e)

def Term.cost (e : Env) : Term → Nat
  | .const x => x
  | .var i => e i
  | .op f a b => max (max (a.cost e) (b.cost e)) (f.std (a.val Op.std e) (b.val Op.std e))

theorem Term.stable (t : Term) (e : Env) (c : Nat) (l : t.cost e < c) :
    t.val (Op.actual c) e = t.val Op.std e ∧ t.val Op.std e < c := by
  induction t with
  | const _ | var _ => exact ⟨rfl,l⟩
  | op f a b ih jh =>
    rw [cost] at l
    obtain ⟨u,r⟩ := ih (by omega)
    obtain ⟨v,s⟩ := jh (by omega)
    rw [val,val,u,v,Op.same f r s]
    exact ⟨rfl,by omega⟩

inductive Form where
  | eq (a b : Term)
  | cmp (a b : Term)
  | bot
  | imp (a b : Form)
  | all (t : Term) (b : Form)

def Form.eval (o : Op → Nat → Nat → Nat) (R : Rel Nat) (e : Env) : Form → Prop
  | .eq a b => a.val o e = b.val o e
  | .cmp a b => R (a.val o e) (b.val o e)
  | .bot => False
  | .imp a b => a.eval o R e → b.eval o R e
  | .all t b => ∀ x, R x (t.val o e) → b.eval o R (push x e)

def Form.cost (e : Env) : Form → Nat
  | .eq a b | .cmp a b => max (a.cost e) (b.cost e)
  | .bot => 0
  | .imp a b => max (a.cost e) (b.cost e)
  | .all t b => max (t.cost e) (peak (fun i => b.cost (push i e)) (t.val Op.std e))

theorem Form.stable (p : Form) (e : Env) (c : Nat) (l : p.cost e < c) :
    p.eval (Op.actual c) (le c) e ↔ p.eval Op.std (· ≤ ·) e := by
  induction p generalizing e with
  | bot => exact Iff.rfl
  | eq a b =>
    rw [cost] at l
    rw [eval,eval,(a.stable e c (by omega)).1,(b.stable e c (by omega)).1]
  | cmp a b =>
    rw [cost] at l
    obtain ⟨v,s⟩ := b.stable e c (by omega)
    rw [eval,eval,(a.stable e c (by omega)).1,v,below s]
  | imp a b ih jh =>
    rw [cost] at l
    rw [eval,eval,ih e (by omega),jh e (by omega)]
  | all t b ih =>
    rw [cost] at l
    obtain ⟨u,h⟩ := t.stable e c (by omega)
    rw [eval,eval,u]
    apply forall_congr'
    intro x
    rw [below h]
    apply imp_congr_right
    intro m
    apply ih
    have u : b.cost (push x e) ≤ peak (fun j => b.cost (push j e)) (t.val Op.std e) :=
      peak_le (fun j => b.cost (push j e)) x _ m
    omega

theorem separate (ps : List Form) :
    ∃ c, (∀ p ∈ ps, p.eval (Op.actual c) (le c) zero ↔ p.eval Op.std (· ≤ ·) zero) ∧
    (∀ x y z, M c x y z ↔ z = x*y) ∧
    ¬∃ P : SetP Nat, P 2 ∧ ∀ x, P x → le c 2 x → ∃ y, P y ∧ lt c x y := by
  have aux : ∃ n, ∀ p ∈ ps, p.cost zero ≤ n := by
    induction ps with
    | nil => exact ⟨0,by simp⟩
    | cons p ps ih =>
      obtain ⟨n,h⟩ := ih
      refine ⟨max (p.cost zero) n,?_⟩
      intro b r
      rcases List.mem_cons.mp r with e|u
      · rw [e]; exact Nat.le_max_left _ _
      exact Nat.le_trans (h b u) (Nat.le_max_right _ _)
  obtain ⟨n,h⟩ := aux
  refine ⟨n+2,fun p m => p.stable _ _ (by have := h p m; omega),
    fun x y z => exact (n+2) x y z (by omega),?_⟩
  rintro ⟨P,a,b⟩
  exact noIncrease _ _ a b

end Reversed
