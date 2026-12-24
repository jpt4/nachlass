/-
Finite fragments of the true closed bounded theory cannot force
the strengthening. This is a semantic lemma, independent of a
particular proof system. It does not use an undecidability theorem.
-/
import MissingValue
set_option autoImplicit false

namespace Fragment
open MissingValue Thinning Standard Quotients
abbrev Env := Nat → Nat
abbrev LogOp := Nat → Nat

-- The remaining fixed operations and atomic tests may be arbitrary.
-- Bound variables use de Bruijn indices. Unary fixed operations are
-- special cases of bin. The bound of all is evaluated before binding.
inductive Term where
  | const (c : Nat)
  | var (i : Nat)
  | bin (f : Nat → Nat → Nat) (s t : Term)
  | logArg (s : Term)

def Term.val (L : LogOp) (e : Env) : Term → Nat
  | .const c => c
  | .var i => e i
  | .bin f s t => f (s.val L e) (t.val L e)
  | .logArg s => L (s.val L e)

def Term.bound (e : Env) : Term → Nat
  | .const _ | .var _ => 0
  | .bin _ s t => max (s.bound e) (t.bound e)
  | .logArg s => max (s.bound e) (s.val Nat.log2 e)

def Agrees (L : LogOp) (n : Nat) := ∀ i, i ≤ n → L i = i.log2

theorem Agrees.below {L : LogOp} {n m : Nat} (a : Agrees L n) (s : m ≤ n) :
    Agrees L m := fun i h => a i (Nat.le_trans h s)

theorem Term.stable (L : LogOp) (e : Env) (t : Term)
    (a : Agrees L (t.bound e)) : t.val L e = t.val Nat.log2 e := by
  induction t with
  | const _ | var _ => rfl
  | bin f s t ih jh =>
    rw [Term.bound] at a
    rw [Term.val,Term.val,ih (a.below (Nat.le_max_left _ _)),
        jh (a.below (Nat.le_max_right _ _))]
  | logArg s ih =>
    rw [Term.bound] at a
    rw [Term.val,Term.val,ih (a.below (Nat.le_max_left _ _))]
    exact a _ (Nat.le_max_right _ _)

def peak (f : Nat → Nat) : Nat → Nat
  | 0 => f 0
  | n+1 => max (peak f n) (f (n+1))

theorem peak_le (f : Nat → Nat) (i n : Nat) (h : i ≤ n) : f i ≤ peak f n := by
  induction n with
  | zero => rw [peak,show i = 0 by omega]; exact Nat.le_refl _
  | succ n ih =>
    rw [peak]
    by_cases t : i = n+1
    · rw [t]; exact Nat.le_max_right _ _
    exact Nat.le_trans (ih (by omega)) (Nat.le_max_left _ _)

def push (i : Nat) (e : Env) : Env
  | 0 => i
  | j+1 => e j

inductive Form where
  | atom (p : Nat → Nat → Prop) (s t : Term)
  | bot
  | imp (p q : Form)
  | all (s : Term) (p : Form)

def Form.holds (L : LogOp) (e : Env) : Form → Prop
  | .atom p s t => p (s.val L e) (t.val L e)
  | .bot => False
  | .imp p q => p.holds L e → q.holds L e
  | .all s p => ∀ i, i ≤ s.val L e → p.holds L (push i e)

def Form.bound (e : Env) : Form → Nat
  | .atom _ s t => max (s.bound e) (t.bound e)
  | .bot => 0
  | .imp p q => max (p.bound e) (q.bound e)
  | .all s p => max (s.bound e)
      (peak (fun i => p.bound (push i e)) (s.val Nat.log2 e))

theorem Form.stable (L : LogOp) (p : Form) (e : Env) (a : Agrees L (p.bound e)) :
    p.holds L e ↔ p.holds Nat.log2 e := by
  induction p generalizing e with
  | bot => exact Iff.rfl
  | atom r s t =>
    rw [Form.bound] at a
    rw [Form.holds,Form.holds,s.stable L e (a.below (Nat.le_max_left _ _)),
        t.stable L e (a.below (Nat.le_max_right _ _))]
  | imp p q ih jh =>
    rw [Form.bound] at a
    rw [Form.holds,Form.holds,ih e (a.below (Nat.le_max_left _ _)),
        jh e (a.below (Nat.le_max_right _ _))]
  | all s p ih =>
    rw [Form.bound] at a
    rw [Form.holds,Form.holds,s.stable L e (a.below (Nat.le_max_left _ _))]
    have b : ∀ i, i ≤ s.val Nat.log2 e → Agrees L (p.bound (push i e)) :=
      fun i h => a.below (Nat.le_trans
        (peak_le (fun j => p.bound (push j e)) i _ h) (Nat.le_max_right _ _))
    exact ⟨fun r i h => (ih _ (b i h)).mp (r i h),
           fun r i h => (ih _ (b i h)).mpr (r i h)⟩

def zero : Env := fun _ => 0
def boundAll : List Form → Nat
  | [] => 0
  | p :: ps => max (p.bound zero) (boundAll ps)

theorem bound_mem {p : Form} {ps : List Form} (h : p ∈ ps) :
    p.bound zero ≤ boundAll ps := by
  induction ps with
  | nil => contradiction
  | cons q qs ih =>
    rw [boundAll]
    rcases List.mem_cons.mp h with e|m
    · rw [e]; exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih m) (Nat.le_max_right _ _)

theorem separate (k : Nat) (ps : List Form) :
    ∃ r, (∀ p ∈ ps, p.holds (log r) zero ↔ p.holds Nat.log2 zero) ∧
      (∀ x, second (· - ·) (exactTest id) (exactTest (width r)) x) ∧
      ¬∃ P, P 2 ∧ Down (· ≤ ·) P ∧ Within P (graph (log r) (k+1)) := by
  let c := boundAll ps + 2
  have hc : 2 ≤ c := by unfold c; omega
  have h := gapLarge k c hc
  refine ⟨gap k c,?_,second_all _,?_⟩
  · intro p hp
    apply Form.stable
    intro i hi
    have u := bound_mem hp
    have v := Nat.lt_two_pow_self (n:=gap k c)
    unfold c at *
    exact normal (Nat.lt_trans (by omega : i < gap k (boundAll ps + 2)) v) (by omega)
  · rintro ⟨P,b,d,t⟩
    exact obstruction k c hc P b d t

end Fragment
