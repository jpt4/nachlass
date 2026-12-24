/-
A fixed arithmetic basis chosen before the Xtab verifier. See
fixed-basis.txt. The coding, soundness, syntax size bounds
and specialization of a uniform proof are hypotheses.
Separate the argument inside the auxiliary theory from the use
of a particular proof of the resulting universal theorem.
-/
import Reported
import ProofCodes
set_option autoImplicit false

namespace FixedBasis
open Guarded hiding shifted order small growthAbove noOutput
open Reported ProofCodes

theorem square (t : Nat) (h : 4 ≤ t) : t*t ≤ 2^t := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases r : 4 ≤ t
    · have hi := ih r
      have lo := Nat.mul_le_mul_right t r
      rw [Nat.succ_mul,Nat.mul_succ,Nat.pow_succ]
      omega
    · have eq : t = 3 := by omega
      rw [eq]
      decide

def limit (a e : Nat) := 2^(2^(4 + len a + 2*e))

-- The outer proof of the instance at parameter k has length polynomial
-- in the bit length of k. Eventually it fits the bound k itself.
theorem fits (a e k : Nat) (h : limit a e ≤ k) : a*(len k)^e ≤ k := by
  unfold limit at h
  have p : k ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) h)
  have u := (Nat.le_log2 p).mpr h
  have q : k.log2 ≠ 0 := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.two_pow_pos _) u)
  have v := (Nat.le_log2 q).mpr u
  let t := k.log2.log2
  have w : 4 + len a + 2*e ≤ t := v
  have base : len k ≤ 2^(t+1) := Nat.lt_log2_self
  have exp : len a + (t+1)*e ≤ k.log2 := by
    have big := Nat.le_trans (square t (by omega)) (Nat.log2_self_le q)
    have b := Nat.mul_le_mul_right t (show len a + 2*e ≤ t by omega)
    have c := Nat.mul_le_mul_left (len a) (show 1 ≤ t by omega)
    have d := Nat.mul_le_mul_left e (show 1 ≤ t by omega)
    rw [Nat.add_mul,Nat.mul_assoc] at b
    rw [Nat.add_mul,Nat.mul_comm t e]
    omega
  have bound := Nat.mul_le_mul (Nat.le_of_lt (Nat.lt_log2_self (n:=a)))
    (Nat.pow_le_pow_left base e)
  rw [← Nat.pow_mul,← Nat.pow_add] at bound
  exact Nat.le_trans bound (Nat.le_trans (Nat.pow_le_pow_of_le (by decide) exp)
    (Nat.log2_self_le p))

theorem leastWitness {P : Nat → Prop} (w : ∃ i, P i) :
    ∃ n, P n ∧ ∀ i, P i → n ≤ i := by
  classical
  obtain ⟨i,h⟩ := w
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases r : ∃ j, j < i ∧ P j
    · obtain ⟨j,l,b⟩ := r
      exact ih j l b
    · exact ⟨i,h,fun j b => Nat.le_of_not_gt (fun l => r ⟨j,l,b⟩)⟩

-- The finite list of matrix shapes records which calculations are
-- eligible. Words in a parameter list or a counterexample must fit z.
def smallList (z : Nat) (xs : List Nat) := ∀ u ∈ xs, u ≤ z

structure Tests where
  count : Nat
  print : Fin count → List Nat → Nat → Nat → Prop
  fails : Fin count → List Nat → List Nat → Prop
  proof : Nat → Nat → Prop

def exception (s : Tests) (z : Nat) :=
  ∃ (i : Fin s.count) (r x : List Nat) (a w d : Nat),
    smallList z (a :: w :: d :: r) ∧ smallList z x ∧
    s.print i r a w ∧ s.proof a d ∧ s.fails i r x

variable {s : Tests}

theorem monotone {n z : Nat} (le : n ≤ z) (h : exception s n) : exception s z := by
  obtain ⟨i,r,x,a,w,d,u,v,t⟩ := h
  exact ⟨i,r,x,a,w,d,fun j l => Nat.le_trans (u j l) le,
    fun j l => Nat.le_trans (v j l) le,t⟩

-- Standard soundness concerns only the selected sentences. It gives
-- eligibility of the arithmetic basis, not an input to the descent.
theorem clear (truth : ∀ i r a w d, s.print i r a w → s.proof a d →
    ∀ x, ¬s.fails i r x) (z : Nat) : ¬exception s z := by
  rintro ⟨i,r,x,a,w,d,_,_,v,h,b⟩
  exact truth _ _ _ _ _ v h _ b

def law (s : Tests) (L : Length) :=
  ∀ z, ¬exception s z → CountLog.defines z (L z)

theorem allowed {n : Nat} (h : exception s n) : law s (shifted n) := by
  intro z hz
  have l : ¬ n ≤ z := fun j => hz (monotone j h)
  rw [CountLog.defines_iff,shifted,if_pos (by omega)]

-- "tree" includes the leading bit check at the reported position.
-- Its width is L(p)+1. No special rule on the parity of p is used.
-- raw is the log-free test on the two ordinary proof numbers. A
-- contradiction derivable from the base alone is ruled out in the
-- application. Thus some proof contains the named Group-3 sentence.
structure Family (s : Tests) where
  k₀ : Nat
  pair : Predicate
  core : Nat → Check
  raw : Nat → Nat → Nat → Prop
  large : ∀ k p q, k₀ ≤ k → raw k p q → 4 ≤ max p q ∧ k < len (max p q)
  unpack : ∀ k a b p q, k₀ ≤ k → pair a b → tree (core k) Nat.log2 a p →
    tree (core k) Nat.log2 b q → raw k p q
  models : Nat → Length → Prop
  groups : ∀ k L, k₀ ≤ k → (∀ x, L x ≤ x) → (∀ x y, x ≤ y → L x ≤ L y) →
    law s L → ¬Conflict pair (tree (core k) L) → models k L
  sound : ∀ k L, k₀ ≤ k → models k L → ∀ p q, ¬raw k p q

variable (f : Family s)

theorem descent {k : Nat} (hk : f.k₀ ≤ k)
    (expose : ∀ p q, f.raw k p q → exception s (max p q)) :
    ∀ p q, ¬f.raw k p q := by
  intro p q bad
  let P := fun n => ∃ i j, f.raw k i j ∧ n = max i j
  have b : ∃ n, P n := ⟨_,p,q,bad,rfl⟩
  obtain ⟨n,⟨i,j,h,e⟩,l⟩ := leastWitness b
  subst n
  have m : f.models k (shifted (max i j)) := by
    apply f.groups k _ hk (Reported.small (f.large k i j hk h).1)
      (order _) (allowed (expose i j h))
    rintro ⟨a,b,u,v,c,x,y⟩
    obtain ⟨hu,r⟩ := survives.mp x
    obtain ⟨hv,t⟩ := survives.mp y
    have least := l (max u v) ⟨u,v,f.unpack k a b u v hk c r t,rfl⟩
    omega
  exact f.sound k _ hk m i j h

-- A fixed bounded matrix and its numerical parameters. The trace
-- for substitution does not have to be unique, only its output does.
structure Instance (f : Family s) where
  i : Fin s.count
  params : Nat → List Nat
  code : Nat → Nat
  diag : Nat → Nat → Nat → Prop
  functional : ∀ k a t, diag k a t → a = code k
  literal : ∀ k a t d p q, s.fails i (params k) [a,t,d,p,q] ↔
    diag k a t ∧ s.proof a d ∧ len d ≤ k ∧ f.raw k p q
  c : Nat
  e : Nat
  traces : ∀ k, ∃ w t, s.print i (params k) (code k) w ∧ diag k (code k) t ∧
    ∀ u ∈ code k :: w :: t :: params k, len u ≤ c * (len k)^e

variable (g : Instance f)

def start := max f.k₀ (limit g.c g.e)

theorem smaller {u n : Nat} (h : len u < len n) : u ≤ n := by
  have l := le_log_mono (x:=n) (y:=u)
  unfold len at h
  omega

-- The proof and all syntax calculations fit in the exception bound.
-- The two counterexample variables p,q already lie below their maximum.
theorem expose {k d : Nat} (hk : start f g ≤ k)
    (u : s.proof (g.code k) d) (v : len d ≤ k) (p q : Nat) (h : f.raw k p q) :
    exception s (max p q) := by
  unfold start at hk
  have l := (f.large k p q (by omega) h).2
  obtain ⟨w,t,a,b,m⟩ := g.traces k
  have ll : smallList (max p q) (g.code k :: w :: t :: g.params k) := by
    intro j x
    apply smaller
    exact Nat.lt_of_le_of_lt (Nat.le_trans (m j x) (fits g.c g.e k (by omega))) l
  have hd := smaller (Nat.lt_of_le_of_lt v l)
  refine ⟨g.i,g.params k,[g.code k,t,d,p,q],g.code k,w,d,?_,?_,a,u,
    (g.literal k _ _ _ _ _).mpr ⟨b,u,v,h⟩⟩
  · intro j x
    simp only [List.mem_cons] at x
    rcases x with rfl|rfl|rfl|h'
    · exact ll _ (by simp)
    · exact ll _ (by simp)
    · exact hd
    · exact ll _ (by simp [h'])
  · have ha := ll (g.code k) (by simp)
    have ht := ll t (by simp)
    simp [smallList,ha,ht,hd,Nat.le_max_left,Nat.le_max_right]

-- The uniform implication to prove inside the auxiliary theory.
-- Use a small canonical trace in expose even for a padded input t.
theorem uniform {k : Nat} (hk : start f g ≤ k) (a t d p q : Nat) :
    ¬ s.fails g.i (g.params k) [a,t,d,p,q] := by
  intro bad
  obtain ⟨j,r,h,b⟩ := (g.literal _ _ _ _ _ _).mp bad
  rw [g.functional k a t j] at r
  have w := hk
  unfold start at w
  exact descent f (by omega : f.k₀ ≤ k) (expose f g hk r h) p q b

theorem standard {k : Nat} (hk : f.k₀ ≤ k) (clean : ∀ p q, ¬ f.raw k p q) :
    f.models k Nat.log2 := by
  apply f.groups _ _ hk Nat.log2_le_self (fun _ _ h => le_log_mono h)
  · intro n _
    rw [CountLog.defines_iff]
  rintro ⟨a,b,p,q,h,u,v⟩
  exact clean p q (f.unpack k a b p q hk h u v)

-- Outside the theory, use the actual proofs obtained by specializing
-- the single uniform derivation. No truth-to-provability rule is used.
theorem eventual (b j : Nat)
    (specialize : ∀ k, start f g ≤ k →
      ∃ d, s.proof (g.code k) d ∧ len d ≤ b*(len k)^j) :
    ∃ K, ∀ k, K ≤ k → f.models k Nat.log2 ∧ ∀ p q, ¬ f.raw k p q := by
  refine ⟨max (start f g) (limit b j),?_⟩
  intro k h
  have l : start f g ≤ k := by omega
  obtain ⟨d,p,t⟩ := specialize k l
  obtain ⟨_,v,_,e,_⟩ := g.traces k
  have short := Nat.le_trans t (fits b j k (by omega))
  have c : ∀ x y, ¬ f.raw k x y := by
    intro x y bad
    exact uniform f g l _ _ _ _ _ ((g.literal k _ _ _ _ _).mpr ⟨e,p,short,bad⟩)
  unfold start at l
  exact ⟨standard f (by omega) c,c⟩

-- A second interpretation when a counterexample is present.
-- The nonstandard application of the arithmetic argument is in prose.
theorem alternative {k c : Nat} (hk : f.k₀ ≤ k) (hc : 4 ≤ c)
    (r : exception s c) (clean : ∀ p q, ¬f.raw k p q) :
    f.models k (shifted c) ∧ ∀ j, ¬ ∃ P, P 2 ∧ Thinning.Down (· ≤ ·) P ∧
      Thinning.Within P (Standard.graph (shifted c) (j+1)) := by
  constructor
  · apply f.groups _ _ hk (Reported.small hc) (order c) (allowed r)
    rintro ⟨a,b,p,t,h,u,v⟩
    exact clean p t (f.unpack k a b p t hk h (survives.mp u).2 (survives.mp v).2)
  · rintro j ⟨P,h,u,v⟩
    exact MissingValue.noCut (growthAbove c (j+1)) _
      (noOutput j c hc) P h u v

end FixedBasis
