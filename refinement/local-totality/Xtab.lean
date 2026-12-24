/-
An external tree construction for the linear-sum step. No assumption
about which integers encode these trees enters this file. The context
lists the branch in reverse order. Costs count nodes below the context.
-/
import Std
set_option autoImplicit false

namespace Xtab

-- one includes permitted axiom insertions and unary expansions. two
-- describes legal splits. Copying a proof under extra parameter-free
-- ancestors preserves old rule applications. If eigenparameters are
-- globally fresh, first rename them apart.
structure System (F : Type) where
  neg : F → F
  imp : F → F → F
  disj : F → F → F
  sentence : F → Prop
  negSent : ∀ a, sentence a → sentence (neg a)
  impSent : ∀ a b, sentence a → sentence b → sentence (imp a b)
  one : List F → F → Prop
  two : List F → F → F → Prop
  weakenOne : ∀ g a t, one g a → (∀ x ∈ t, sentence x) → one (g ++ t) a
  weakenTwo : ∀ g a b t, two g a b → (∀ x ∈ t, sentence x) → two (g ++ t) a b
  lem : ∀ g a, sentence a → one g (disj a (neg a))
  splitOr : ∀ g a b, disj a b ∈ g → two g a b
  splitImp : ∀ g a b, imp a b ∈ g → two g (neg a) b

variable {F : Type} {s : System F}

inductive Closed (s : System F) : List F → Nat → Prop where
  | pair {g a} : a ∈ g → s.neg a ∈ g → Closed s g 0
  | next {g a n} : s.one g a → Closed s (a::g) n → Closed s g (1+n)
  | fork {g a b n m} : s.two g a b → Closed s (a::g) n → Closed s (b::g) m →
      Closed s g (2+n+m)

def Proof (s : System F) (a : F) (n : Nat) := Closed s [s.neg a] n

theorem weaken {g : List F} {n : Nat} (p : Closed s g n) (t : List F)
    (h : ∀ x ∈ t, s.sentence x) : Closed s (g ++ t) n := by
  induction p with
  | pair x y => exact .pair (List.mem_append_left t x) (List.mem_append_left t y)
  | next a _ ih => exact .next (s.weakenOne _ _ _ a h) ih
  | fork b _ _ l r => exact .fork (s.weakenTwo _ _ _ _ b h) l r

-- The LEM formula is an ancestor as well. It must incur no parameter
-- side conditions when pasting a closed proof.
theorem eliminate {a : F} {g : List F} {n m : Nat}
    (sa : s.sentence a)
    (pos : Closed s (a :: s.disj a (s.neg a) :: g) n)
    (neg : Closed s (s.neg a :: s.disj a (s.neg a) :: g) m) :
    Closed s g (1 + (2+n+m)) :=
  .next (s.lem g a sa) (.fork (s.splitOr _ _ _ (by simp)) pos neg)

def LemSent (s : System F) :=
  ∀ a, s.sentence a → s.sentence (s.disj a (s.neg a))

theorem combine {a b : F} {n m : Nat} (cl : LemSent s)
    (sa : s.sentence a) (sb : s.sentence b)
    (pa : Proof s a n) (pab : Proof s (s.imp a b) m) :
    Proof s b (n+m+8) := by
  have si := s.impSent _ _ sa sb
  let g := [s.neg b]
  let t := s.disj a (s.neg a) :: g
  have ht : ∀ x ∈ t, s.sentence x := by
    simp only [t,g,List.mem_cons,List.not_mem_nil,or_false]
    rintro x (rfl|rfl)
    · exact cl a sa
    · exact s.negSent _ sb
  let u := s.disj (s.imp a b) (s.neg (s.imp a b)) :: a :: t
  have hu : ∀ x ∈ u, s.sentence x := by
    simp only [u,List.mem_cons]
    rintro x (rfl|rfl|h)
    · exact cl _ si
    · exact sa
    · exact ht x h
  have q : Closed s (s.imp a b :: u) (2+0+0) :=
    .fork (s.splitImp _ a b (by simp))
      (.pair (a:=a) (by simp [u]) (by simp))
      (.pair (a:=b) (by simp) (by simp [u,t,g]))
  have l := eliminate (g:=a :: t) si q (weaken pab u hu)
  have answer := eliminate (g:=g) sa l (weaken pa t ht)
  rw [show n+m+8 = 1 + (2 + (1 + (2 + (2 + 0 + 0) + m)) + n) by omega]
  exact answer

end Xtab

namespace Xtab
variable {F : Type} {s : System F}

-- Use a fixed theorem, e.g. a universal closure, with a single
-- permitted instantiation. No proof of the instance is assumed.
theorem specialize {a b : F} {n : Nat} (cl : LemSent s)
    (sa : s.sentence a) (sb : s.sentence b)
    (inst : ∀ g, a ∈ g → s.one g b) (pa : Proof s a n) :
    Proof s b (n+4) := by
  let g := [s.neg b]
  let t := s.disj a (s.neg a) :: g
  have ht : ∀ x ∈ t, s.sentence x := by
    simp only [t,g,List.mem_cons,List.not_mem_nil,or_false]
    rintro x (rfl|rfl)
    · exact cl a sa
    · exact s.negSent _ sb
  have l : Closed s (a::t) (1+0) :=
    .next (inst _ (by simp)) (.pair (a:=b) (by simp) (by simp [t,g]))
  have answer := eliminate (g:=g) sa l (weaken pa t ht)
  rw [show n+4 = 1 + (2 + (1+0) + n) by omega]
  exact answer

-- Membership of numerals built from 0 by binary appending. The first
-- list entry is the least significant digit and the last step taken.
def value : List Bool → Nat
  | [] => 0
  | b::bs => 2*value bs + (if b then 1 else 0)

theorem digits (l n : Nat) (a : n < 2^l) :
    ∃ bs, bs.length = l ∧ value bs = n := by
  induction l generalizing n with
  | zero =>
    rw [Nat.pow_zero] at a
    exact ⟨[],rfl,show 0 = n by omega⟩
  | succ l ih =>
    rw [Nat.pow_succ] at a
    obtain ⟨bs,h,v⟩ := ih (n/2) (by omega)
    refine ⟨decide (n%2 = 1) :: bs,by simp [h],?_⟩
    rw [value,v]
    split <;> simp_all only [decide_eq_true_eq] <;> omega

structure Templates (s : System F) (mem : List Bool → F) (rule : Bool → F)
    (start limit : Nat) : Prop where
  cl : LemSent s
  sent : ∀ bs, s.sentence (mem bs)
  base : Proof s (mem []) start
  ruleSent : ∀ b, s.sentence (rule b)
  proved : ∀ b, ∃ n, n ≤ limit ∧ Proof s (rule b) n
  inst : ∀ b bs g, rule b ∈ g → s.one g (s.imp (mem bs) (mem (b::bs)))

theorem writeWord {mem : List Bool → F} {rule : Bool → F} {start limit : Nat}
    (t : Templates s mem rule start limit) (bs : List Bool) :
    ∃ n, n ≤ start + bs.length * (limit+12) ∧ Proof s (mem bs) n := by
  induction bs with
  | nil => exact ⟨start,by simp,t.base⟩
  | cons b bs ih =>
    obtain ⟨n,hn,p⟩ := ih
    obtain ⟨m,hm,q⟩ := t.proved b
    have i := specialize t.cl (t.ruleSent b)
      (s.impSent _ _ (t.sent bs) (t.sent (b::bs))) (t.inst b bs) q
    refine ⟨n+(m+4)+8,?_,combine t.cl (t.sent _) (t.sent _) p i⟩
    rw [List.length_cons,Nat.succ_mul]
    omega

theorem writeNumeral {mem : List Bool → F} {rule : Bool → F} {start limit : Nat}
    (t : Templates s mem rule start limit) (p : Nat) :
    ∃ bs n, value bs = p ∧ n ≤ start + (p.log2+1) * (limit+12) ∧ Proof s (mem bs) n := by
  obtain ⟨bs,h,v⟩ := digits (p.log2+1) p Nat.lt_log2_self
  obtain ⟨n,b,e⟩ := writeWord t bs
  exact ⟨bs,n,v,h ▸ b,e⟩
end Xtab

namespace Xtab
variable {F : Type} {s : System F}

-- Combine the n+1 ground instances of a true bounded universal.
-- K bounds each proof of an instance and each instantiated joining
-- rule. A negative instance instead needs only one counterexample.
def AtMost (s : System F) (a : F) (k : Nat) := ∃ m, m ≤ k ∧ Proof s a m

theorem accumulate {A All : Nat → F} (cl : LemSent s)
    (sa : ∀ i, s.sentence (A i)) (su : ∀ i, s.sentence (All i))
    (n k : Nat) (each : ∀ i, i ≤ n → AtMost s (A i) k)
    (zero : AtMost s (s.imp (A 0) (All 0)) k)
    (join : ∀ i, i < n → AtMost s (s.imp (All i) (s.imp (A (i+1)) (All (i+1)))) k) :
    AtMost s (All n) ((n+1)*(2*k+16)) := by
  induction n with
  | zero =>
    obtain ⟨p,hp,a⟩ := each 0 (Nat.le_refl _)
    obtain ⟨q,hq,b⟩ := zero
    exact ⟨p+q+8,by simp; omega,combine cl (sa 0) (su 0) a b⟩
  | succ n ih =>
    obtain ⟨p,hp,a⟩ := ih (fun i hi => each i (Nat.le_succ_of_le hi))
      (fun i hi => join i (Nat.lt_succ_of_lt hi))
    obtain ⟨q,hq,b⟩ := each (n+1) (Nat.le_refl _)
    obtain ⟨r,hr,c⟩ := join n (Nat.lt_succ_self _)
    have t := combine cl (su n) (s.impSent _ _ (sa _) (su _)) a c
    refine ⟨_,?_,combine cl (sa _) (su _) b t⟩
    rw [Nat.succ_mul]
    omega
end Xtab
