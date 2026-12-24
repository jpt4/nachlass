/-
Passage from bounds on binary lengths to bounded certificate laws,
then from those laws to the two internal derivability implications.
All assumptions about a particular encoding remain explicit.
-/
import Thinning
set_option autoImplicit false
namespace ProofCodes
open Thinning Standard

-- At least one bit even for 0.
def len (n : Nat) := n.log2+1
def iter : Nat → Nat → Nat
  | 0, p => p
  | k+1, p => growth 1 (iter k p)

theorem iterLarge (k p : Nat) (a : 2 ≤ p) : 2 ≤ iter k p := by
  induction k with
  | zero => exact a
  | succ k ih =>
    exact Nat.le_trans (Nat.le_trans ih (Nat.le_of_lt (sqStrict ih)))
      (squareLower 1 (iter k p))

theorem lenLower (p : Nat) (a : 2 ≤ p) :
    len p * len p ≤ (growth 1 p).log2 := by
  have h : 1 ≤ p.log2 := (Nat.le_log2 (by omega)).2 (by show 2 ≤ p; omega)
  have b : p.log2 ≤ (p+1).log2 := (Nat.le_log2 (by omega)).mpr
    (Nat.le_trans (Nat.log2_self_le (by omega)) (Nat.le_succ _))
  rw [growth,growth,Nat.log2_two_pow]
  unfold len
  exact Nat.mul_le_mul (by omega) (by omega)

theorem lenIter (p k : Nat) (a : 2 ≤ p) : (len p)^(2^k) ≤ len (iter k p) := by
  induction k with
  | zero => simp [iter]
  | succ k ih =>
    rw [Nat.pow_succ,Nat.pow_mul,Nat.pow_two,iter]
    exact Nat.le_trans (Nat.mul_le_mul ih ih)
      (Nat.le_succ_of_le (lenLower _ (iterLarge k p a)))

-- K does not depend on p or q. This estimate also covers small codes.
def rounds (a d : Nat) := (d + a.log2 + 1).log2 + 1

theorem covers (p q a d : Nat) (h : 2 ≤ p) (b : len q ≤ a * (len p)^d) :
    q ≤ iter (rounds a d) p := by
  have l : 2 ≤ len p :=
    Nat.succ_le_succ ((Nat.le_log2 (by omega)).2 (by show 2 ≤ p; omega))
  have e : a.log2+1+d ≤ 2^(rounds a d) := by
    rw [show a.log2+1+d = d+a.log2+1 by omega]
    exact Nat.le_of_lt Nat.lt_log2_self
  -- Strict domination of the coefficient ensures at least one more bit.
  have strict : a < (len p)^(a.log2+1) :=
    Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_left l _)
  have m := Nat.mul_lt_mul_of_pos_right strict
    (Nat.pow_pos (n:=d) (by omega : 0 < len p))
  rw [← Nat.pow_add] at m
  have j := Nat.lt_of_le_of_lt b (Nat.lt_of_lt_of_le m
    (Nat.le_trans (Nat.pow_le_pow_of_le l e) (lenIter p (rounds a d) h)))
  unfold len at j
  have a₂ := iterLarge (rounds a d) p h
  have hq := Nat.pow_le_pow_of_le (by decide : 1 < 2)
    (show q.log2+1 ≤ (iter (rounds a d) p).log2 by omega)
  exact Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self)
    (Nat.le_trans hq (Nat.log2_self_le (by omega)))

theorem chainEq (n p w : Nat) (c : Chain (graph Nat.log2 1) n p w) :
    w = iter n p := by
  induction n generalizing w with
  | zero => exact Eq.symm c
  | succ n ih =>
    have splitLast : ∀ k x z, Chain (graph Nat.log2 1) (k+1) x z →
        ∃ y, Chain (graph Nat.log2 1) k x y ∧ graph Nat.log2 1 y z := by
      intro k
      induction k with
      | zero =>
        intro x z h
        obtain ⟨y,r,e⟩ := h
        exact ⟨x,rfl,(show y = z from e) ▸ r⟩
      | succ k hk =>
        intro x z h
        obtain ⟨y,r,t⟩ := h
        obtain ⟨v,s,g⟩ := hk y z t
        exact ⟨v,⟨y,r,s⟩,g⟩
    obtain ⟨z,h,g⟩ := splitLast n p w c
    rw [iter,← ih z h]
    exact (graph_iff _ _ _).mp g

-- A standard construction with polynomial output length supplies
-- a universal bounded extraction implication for that construction.
theorem bound (a d : Nat) (A : Nat → Prop) (R : Nat → Nat → Prop)
    (procedure : ∀ p, 2 ≤ p → A p → ∃ q, len q ≤ a*(len p)^d ∧ R p q)
    (p w : Nat) (hp : 2 ≤ p) (h : A p)
    (c : Chain (graph Nat.log2 1) (rounds a d) p w) :
    ∃ q, q ≤ w ∧ R p q := by
  obtain ⟨q,b,t⟩ := procedure p hp h
  rw [chainEq _ _ _ c]
  exact ⟨q,covers _ _ _ _ hp b,t⟩

end ProofCodes

namespace ProofCodes
open Thinning
variable {U : Type} {le G : Rel U} {P : SetP U} {top : U → U → U}

-- For each fixed sentence, A is the predicate of being its proof.
def Prov (P A : SetP U) := ∃ p, P p ∧ A p

structure Region (le G : Rel U) (P : SetP U) (top : U → U → U) : Prop where
  down : Down le P
  witnesses : Within P G
  pad : ∀ x y, P x → P y → P (top x y)

theorem region {two : U} (d : Down le P) (t : P two) (g : Within P G)
    (mx : ∀ p r, top p r = two ∨ top p r = p ∨ top p r = r) : Region le G P top := by
  refine ⟨d,g,?_⟩
  intro p r hp hr
  rcases mx p r with e|e|e <;> rw [e] <;> assumption

-- A, AB, B check proofs of the two premisses and conclusion. The
-- hypothesis is a bounded certificate law when those checks are bounded.
theorem internalMP (c : Region le G P top) (A AB B : SetP U) (n : Nat)
    (glue : ∀ p r w, A p → AB r → Chain G n (top p r) w →
      ∃ q, le q w ∧ B q) (a : Prov P A) (b : Prov P AB) : Prov P B := by
  obtain ⟨p,hp,x⟩ := a
  obtain ⟨r,hr,y⟩ := b
  obtain ⟨w,hw,z⟩ := chainWithin c.witnesses n _ (c.pad _ _ hp hr)
  obtain ⟨q,hq,t⟩ := glue p r w x y z
  exact ⟨q,c.down w q hw hq,t⟩

-- A checks a proof of the original sentence. BoxA checks a proof
-- of its restricted provability. Mem p and Check p check proofs of
-- the two conjuncts at the numeral for p. All are predicates on codes.
theorem internalCheck (c : Region le G P top) (A BoxA : SetP U)
    (Mem Check : Rel U) (j k m : Nat)
    (print : ∀ p w, Chain G j (top p p) w → ∃ q, le q w ∧ Mem p q)
    (verify : ∀ p w, A p → Chain G k (top p p) w → ∃ r, le r w ∧ Check p r)
    (introBox : ∀ p q r w, Mem p q → Check p r →
      Chain G m (top p (top q r)) w → ∃ s, le s w ∧ BoxA s)
    (a : Prov P A) : Prov P BoxA := by
  obtain ⟨p,hp,x⟩ := a
  have e := c.pad _ _ hp hp
  obtain ⟨v,hv,y⟩ := chainWithin c.witnesses j _ e
  obtain ⟨q,hq,b⟩ := print p v y
  obtain ⟨u,hu,z⟩ := chainWithin c.witnesses k _ e
  obtain ⟨r,hr,t⟩ := verify p u x z
  have g := c.pad _ _ (c.down _ _ hv hq) (c.down _ _ hu hr)
  obtain ⟨w,hw,f⟩ := chainWithin c.witnesses m _ (c.pad _ _ hp g)
  obtain ⟨s,hs,i⟩ := introBox p q r w b t f
  exact ⟨s,c.down _ _ hw hs,i⟩

end ProofCodes

namespace ProofCodes

-- Fixed-point argument at the metalevel. The names below are
-- sentences. The connective and theorem predicate are abstract.
-- No coding, diagonal lemma, or internal reflection principle is
-- postulated as a global axiom.
structure Calculus (F : Type) (Th : F → Prop) (arr : F → F → F) : Prop where
  mp : ∀ {a b}, Th (arr a b) → Th a → Th b
  comp : ∀ {a b c}, Th (arr a b) → Th (arr b c) → Th (arr a c)
  share : ∀ {a b c}, Th (arr a (arr b c)) → Th (arr a b) → Th (arr a c)

variable {F : Type} {Th : F → Prop} {arr : F → F → F} {box : F → F}

theorem diagonal
    (logic : Calculus F Th arr)
    (nec : ∀ {a}, Th a → Th (box a))
    (dist : ∀ a b, Th (arr (box (arr a b)) (arr (box a) (box b))))
    (check : ∀ a, Th (arr (box a) (box (box a))))
    (g b : F) (outward : Th (arr g (arr (box g) b)))
    (inward : Th (arr (arr (box g) b) g))
    (anti : Th (arr (box b) b)) : Th b := by
  have lift := logic.mp (dist g (arr (box g) b)) (nec outward)
  have first := logic.comp lift (dist (box g) b)
  have second := logic.share first (check g)
  have consequence := logic.comp second anti
  have fixed := logic.mp inward consequence
  exact logic.mp consequence (nec fixed)

end ProofCodes
