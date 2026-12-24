/-
An independent test of the broad reading of LFCS Group 1. The
proof relation uses a record with an even, positive number of data
bits. Its remaining bounded tests and Pair omit the primitive L.

Axiom enumeration and Xtab soundness are metamathematical inputs.
This file checks the order of the model argument. In particular no
absence of actual proof pairs is assumed to define the temporary
interpretation of L.
-/
import MissingValue
import CountLog
set_option autoImplicit false

namespace Guarded
open Thinning
abbrev Length := Nat → Nat
abbrev Check := Nat → Nat → Nat → Prop
abbrev Predicate := Nat → Nat → Prop

-- C contains all checks other than the length condition. The conclusion
-- code a is part of the input and no larger than the entire record p.
def record (C : Check) (L : Length) (a p : Nat) : Prop :=
  a ≤ p ∧ ∃ t, t ≤ p ∧ 0 < t ∧ 2*t = L p ∧ C a p t

def reference (C : Check) (a p : Nat) : Prop :=
  a ≤ p ∧ ∃ t, t ≤ p ∧ 0 < t ∧ CountLog.defines p (2*t) ∧ C a p t

theorem correct (C : Check) (a p : Nat) :
    record C Nat.log2 a p ↔ reference C a p := by
  simp only [record,reference,CountLog.defines_iff]

-- Factor the common length test out of the two branches of the
-- substitution formula in Willard 2005, equation (7).
def subCheck (B : Check) (X : Nat → Check) (Sub : Predicate)
    (n a p t : Nat) := B a p t ∨ ∃ h, h ≤ p ∧ Sub n h ∧ X h a p t

theorem substitution (B : Check) (X : Nat → Check) (Sub : Predicate)
    (n : Nat) (L : Length) (a p : Nat) :
    record (subCheck B X Sub n) L a p ↔
    record B L a p ∨ ∃ h, h ≤ p ∧ Sub n h ∧ record (X h) L a p := by
  constructor
  · rintro ⟨u,t,v,w,r,b|⟨h,hp,s,x⟩⟩
    · exact .inl ⟨u,t,v,w,r,b⟩
    · exact .inr ⟨h,hp,s,u,t,v,w,r,x⟩
  · rintro (⟨u,t,v,w,r,b⟩|⟨h,hp,s,u,t,v,w,r,x⟩)
    · exact ⟨u,t,v,w,r,Or.inl b⟩
    · exact ⟨u,t,v,w,r,Or.inr ⟨h,hp,s,x⟩⟩

def Conflict (pair pr : Predicate) :=
  ∃ a b p q, pair a b ∧ pr a p ∧ pr b q

def Bad (pair : Predicate) (C : Check) (n : Nat) :=
  ∃ a, a ≤ n ∧ ∃ b, b ≤ n ∧ ∃ p, p ≤ n ∧ ∃ q, q ≤ n ∧
    pair a b ∧ reference C a p ∧ reference C b q

variable {pair : Predicate} {C : Check}

theorem mono {n m : Nat} (a : Bad pair C n) (h : n ≤ m) : Bad pair C m := by
  obtain ⟨x,hx,y,hy,p,hp,q,hq,c⟩ := a
  exact ⟨x,Nat.le_trans hx h,y,Nat.le_trans hy h,p,Nat.le_trans hp h,
    q,Nat.le_trans hq h,c⟩

theorem positive {n : Nat} (a : Bad pair C n) : 0 < n := by
  obtain ⟨x,_,_,_,p,hp,_,_,_,u,_⟩ := a
  obtain ⟨_,t,ht,pos,_⟩ := u
  omega

theorem detectable {a b p q : Nat}
    (r : pair a b) (u : reference C a p) (v : reference C b q) :
    Bad pair C (max p q) :=
  ⟨a,Nat.le_trans u.1 (Nat.le_max_left _ _),
   b,Nat.le_trans v.1 (Nat.le_max_right _ _),
   p,Nat.le_max_left _ _,q,Nat.le_max_right _ _,r,u,v⟩

-- Round even values UP to odd values wherever Bad holds. This is
-- defined directly using the reference test and ordinary integers.
noncomputable def adjust (E : SetP Nat) (n : Nat) : Nat := by
  classical
  exact if E n then 2*(n.log2/2)+1 else n.log2

noncomputable abbrev altered (pair : Predicate) (C : Check) := adjust (Bad pair C)

theorem le_log_mono {x y : Nat} (h : x ≤ y) : x.log2 ≤ y.log2 := by
  by_cases z : x = 0
  · subst x; have := Nat.log2_le_self 0; omega
  exact (Nat.le_log2 (n:=y) (by omega)).mpr (Nat.le_trans (Nat.log2_self_le z) h)

theorem adjust_mono {E : SetP Nat} (up : ∀ x y, x ≤ y → E x → E y)
    (x y : Nat) (h : x ≤ y) : adjust E x ≤ adjust E y := by
  have := le_log_mono h
  have s := up x y h
  unfold adjust
  split <;> split <;> first | omega | contradiction | solve_by_elim

theorem adjust_small {E : SetP Nat} (pos : ∀ x, E x → 0 < x) (x : Nat) :
    adjust E x ≤ x := by
  unfold adjust
  split
  · rename_i h
    have a := pos _ h
    have l : x.log2 < x := (Nat.log2_lt (by omega)).mpr Nat.lt_two_pow_self
    omega
  exact Nat.log2_le_self _

-- H is any further bounded exception, independent of primitive L.
def Guard (pair : Predicate) (C : Check) (H : SetP Nat) (L : Length) :=
  ∀ n, ¬Bad pair C n → ¬H n → CountLog.defines n (L n)

theorem obeys (pair : Predicate) (C : Check) (H : SetP Nat) :
    Guard pair C H (altered pair C) := by
  intro n h _
  rw [CountLog.defines_iff,altered,adjust,if_neg h]

theorem surviving {a p : Nat} (u : record C (altered pair C) a p) :
    reference C a p ∧ ¬Bad pair C p := by
  obtain ⟨le,t,ht,pos,h,k⟩ := u
  unfold altered adjust at h
  split at h
  · omega
  · rename_i e
    exact ⟨⟨le,t,ht,pos,(CountLog.defines_iff _ _).mpr h,k⟩,e⟩

theorem noRecordedPair (pair : Predicate) (C : Check) :
    ¬Conflict pair (record C (altered pair C)) := by
  rintro ⟨a,b,p,q,r,u,v⟩
  obtain ⟨up,hn⟩ := surviving u
  obtain ⟨vq,hm⟩ := surviving v
  have h := detectable r up vq
  rcases Nat.le_total p q with l|l
  · rw [Nat.max_eq_right l] at h; exact hm h
  · rw [Nat.max_eq_left l] at h; exact hn h

-- Models L means the ordinary natural numbers with the indicated
-- interpretation of the primitive L satisfy all axioms of the system.
-- Soundness is relative to *each* such model. It refers to actual
-- proof trees identified by reference, independently of L.
structure Interpretation (pair : Predicate) (C : Check) (H : SetP Nat)
    (Models : Length → Prop) (Holds : Length → Nat → Prop) : Prop where
  groups : ∀ L, (∀ x, L x ≤ x) → (∀ x y, x ≤ y → L x ≤ L y) →
    Guard pair C H L → ¬Conflict pair (record C L) → Models L
  sound : ∀ L, Models L → ∀ a p, reference C a p → Holds L a
  neg : ∀ L a b, pair a b → Holds L a → Holds L b → False

variable {H : SetP Nat} {Models : Length → Prop} {Holds : Length → Nat → Prop}

theorem intendedModel (i : Interpretation pair C H Models Holds) :
    Models Nat.log2 ∧ (∀ n, ¬Bad pair C n) ∧ ¬Conflict pair (reference C) := by
  let L := altered pair C
  have m : Models L := i.groups L (adjust_small (fun _ h => positive h))
    (adjust_mono (fun _ _ h b => mono b h))
    (obeys pair C H) (noRecordedPair pair C)
  have absent : ¬Conflict pair (reference C) := by
    rintro ⟨a,b,p,q,r,u,v⟩
    exact i.neg L a b r (i.sound L m _ _ u) (i.sound L m _ _ v)
  have safe : ∀ n, ¬Bad pair C n := by
    rintro n ⟨a,_,b,_,p,_,q,_,z⟩
    exact absent ⟨a,b,p,q,z⟩
  have eq : L = Nat.log2 := by
    funext n
    rw [show L n = altered pair C n from rfl,altered,adjust,if_neg (safe n)]
  exact ⟨eq ▸ m,safe,absent⟩

-- In a separate model activate the rounding at a threshold c.
-- Now every record at or above c fails the length test.
noncomputable abbrev shifted (c : Nat) := adjust (fun n => c ≤ n)

theorem shortOnly (c a p : Nat) (C : Check) :
    record C (shifted c) a p ↔ p < c ∧ reference C a p := by
  by_cases lt : p < c
  · rw [← correct,record,record,shifted,adjust,if_neg (by omega)]
    simp [lt]
  constructor
  · rintro ⟨_,t,_,_,eq,_⟩
    rw [shifted,adjust,if_pos (by omega)] at eq
    omega
  · exact fun h => False.elim (lt h.1)

theorem differs (a c : Nat) (large : ∀ n, ∃ p, n ≤ p ∧ reference C a p) :
    ∃ p, reference C a p ∧ ¬record C (shifted c) a p := by
  obtain ⟨p,hp,t⟩ := large c
  exact ⟨p,t,fun u => Nat.not_lt_of_le hp ((shortOnly _ _ _ _).mp u).1⟩

theorem order (c : Nat) (x y : Nat) (h : x ≤ y) : shifted c x ≤ shifted c y :=
  adjust_mono (fun _ _ r s => Nat.le_trans s r) x y h

theorem small {c : Nat} (hc : 2 ≤ c) (x : Nat) : shifted c x ≤ x :=
  adjust_small (fun _ h => Nat.lt_of_lt_of_le (by omega : 0 < c) h) x

theorem lower (c x : Nat) : x.log2 ≤ shifted c x := by
  unfold shifted adjust; split <;> omega

theorem growthAbove (c : Nat) (k x y : Nat) (hx : 2 ≤ x)
    (g : Standard.graph (shifted c) k x y) : x < y := by
  apply MissingValue.above (order c) _ k x y hx g
  intro t ht
  exact Nat.le_trans ((Nat.le_log2 (by omega)).mpr (by show 2 ≤ t+1; omega))
    (lower c _)

theorem noOutput (k c : Nat) (hc : 2 ≤ c) (y : Nat) :
    ¬Standard.graph (shifted c) (k+1) (2^c-1) y := by
  intro g
  rw [Standard.graph,Nat.sub_add_cancel (Nat.pow_pos (by decide))] at g
  have l := lower c (2^c)
  rw [Nat.log2_two_pow] at l
  have hi := growthAbove c _ _ _ (by omega) g.2
  have u : c < shifted c y := by omega
  have big : c < y := Nat.lt_of_lt_of_le u (small hc _)
  have odd : shifted c y % 2 = 1 := by
    rw [shifted,adjust,if_pos (by omega)]; omega
  have t := g.2
  cases k with
  | zero =>
    rw [Standard.graph,Standard.mult_iff,Nat.mul_assoc] at t
    omega
  | succ k =>
    rw [Standard.graph] at t
    rcases t.1 with e|⟨_,e⟩
    · omega
    generalize v : shifted c y = z at *
    rw [shifted,adjust,adjust,if_pos (by omega),if_pos (by omega)] at e
    have j := (Standard.jump z).mp (Or.inr ⟨by omega,by omega⟩)
    cases f : z.log2 with
    | zero => rw [f,Nat.pow_zero] at j; omega
    | succ n => rw [f,Nat.pow_succ] at j; omega

-- Every even width remains available. This is enough for J₂.
def bitWidth (L : Length) (n : Nat) := if n = 0 then 0 else L n + 1

theorem second_all (c x : Nat) :
    Quotients.second (· - ·) (Standard.exactTest id)
      (Standard.exactTest (bitWidth (shifted c))) x := by
  have even : ∀ m, m % 2 = 0 → ∃ t, bitWidth (shifted c) t = m := by
    intro m h
    by_cases z : m = 0
    · exact ⟨0,by simp [bitWidth,z]⟩
    have pos := Nat.pow_pos (n:=m-1) (by decide : 0 < 2)
    refine ⟨2^(m-1),?_⟩
    rw [bitWidth,if_neg (Nat.ne_of_gt pos),shifted,adjust,Nat.log2_two_pow]
    split <;> omega
  have dense : ∀ v, ∃ t, bitWidth (shifted c) t = v ∨ bitWidth (shifted c) t = v+1 := by
    intro v
    by_cases e : v % 2 = 0
    · obtain ⟨t,ht⟩ := even v e
      exact ⟨t,.inl ht⟩
    obtain ⟨t,ht⟩ := even (v+1) (by omega)
    exact ⟨t,.inr ht⟩
  refine ⟨MissingValue.first_all x,?_⟩
  intro u
  obtain ⟨z,hz⟩ := MissingValue.quotient dense x u
  exact ⟨z,fun _ => ⟨MissingValue.first_all z,hz⟩⟩

-- These calculations use a standard domain. In the paper argument
-- their fixed-level arithmetic versions are applied inside a PA model
-- to each predicate definable there, with parameters.
theorem exceptionModel (i : Interpretation pair C H Models Holds)
    (c : Nat) (hc : 2 ≤ c) (trigger : ∀ n, c ≤ n → H n) :
    Models (shifted c) ∧ ∀ k, ¬∃ P, P 2 ∧ Down (· ≤ ·) P ∧
      Within P (Standard.graph (shifted c) (k+1)) := by
  constructor
  · apply i.groups _ (small hc) (order c)
    · intro n _ hn
      rw [CountLog.defines_iff,shifted,adjust,if_neg (fun h => hn (trigger _ h))]
    · rintro ⟨a,b,p,q,r,u,v⟩
      exact (intendedModel i).2.2 ⟨a,b,p,q,r,((shortOnly _ _ _ _).mp u).2,
        ((shortOnly _ _ _ _).mp v).2⟩
  · rintro k ⟨P,b,d,t⟩
    exact MissingValue.noCut (growthAbove c (k+1)) _ (noOutput k c hc) P b d t

end Guarded
