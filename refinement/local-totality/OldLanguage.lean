/-
The older language may lack a primitive for addition or doubling.
This file checks bounded replacements, including the cases 0 and 1.
-/
import Quotients
set_option autoImplicit false
namespace Thinning
variable {U : Type}

-- A further bounded-matrix condition gives ordinary arithmetic on
-- the cut. Here A and M are relations even when addition is total.
def Room (le : Rel U) (top : U → U → U)
    (G T : Rel U) (A M : U → U → U → Prop) : Prop :=
  ∀ x u z, G (top x u) z →
    (∀ v, T x v → le v z) ∧
    (∃ a, le a z ∧ A x u a) ∧ (∃ m, le m z ∧ M x u m)

def BinaryWithin (P : SetP U) (R : U → U → U → Prop) : Prop :=
  ∀ x u, P x → P u → ∃ y, P y ∧ R x u y

theorem arithmetic {le : Rel U} {P : SetP U} {two : U} {top : U → U → U}
    {G T : Rel U} {A M : U → U → U → Prop}
    (d : Down le P) (b : P two) (g : Within P G)
    (mx : ∀ x u, top x u = two ∨ top x u = x ∨ top x u = u)
    (a : Room le top G T A M) :
    Preserves P T ∧ BinaryWithin P A ∧ BinaryWithin P M := by
  have h : ∀ x u, P x → P u → ∃ z, P z ∧ G (top x u) z := by
    intro x u hx hu
    apply g
    rcases mx x u with e|e|e
    · exact e.symm ▸ b
    · exact e.symm ▸ hx
    · exact e.symm ▸ hu
  constructor
  · intro x v hx t
    obtain ⟨z,hz,e⟩ := h x x hx hx
    exact d z v hz ((a x x z e).1 v t)
  constructor
  · intro x u hx hu
    obtain ⟨z,hz,e⟩ := h x u hx hu
    obtain ⟨y,hy,s⟩ := (a x u z e).2.1
    exact ⟨y,d z y hz hy,s⟩
  · intro x u hx hu
    obtain ⟨z,hz,e⟩ := h x u hx hu
    obtain ⟨y,hy,s⟩ := (a x u z e).2.2
    exact ⟨y,d z y hz hy,s⟩

-- External iteration for a fixed numeral. No induction over U.
theorem numerals {le T : Rel U} {P : SetP U} {two : U}
    (d : Down le P) (b : P two) (p : Preserves P T)
    (num : Nat → U) (z : le (num 0) two)
    (s : ∀ n, T (num n) (num (n+1))) (n : Nat) : P (num n) := by
  induction n with
  | zero => exact d _ _ b z
  | succ n ih => exact p _ _ ih (s n)

end Thinning

namespace Standard
open Thinning Quotients

def oldLog (x : Nat) := bits x - 1
def succRel (x v : Nat) := v - x = 1
def addRel (x u a : Nat) := (u = 0 ∧ a = x) ∨ (u ≠ 0 ∧ a - x = u)

theorem oldLog_eq (x : Nat) : oldLog x = x.log2 := by
  by_cases h : x = 0
  · subst x; have := Nat.log2_le_self 0; rw [oldLog,bits,if_pos rfl]; omega
  simp [oldLog,bits,h]

theorem succ_iff (x v : Nat) : succRel x v ↔ v = x+1 := by
  unfold succRel; omega

theorem add_iff (x u a : Nat) : addRel x u a ↔ a = x + u := by
  unfold addRel; omega

-- Bounded formula in the seven non-growth primitives and the
-- constants 0, 1, 2. The two existential variables are bounded by y.
def oldGraph (x y : Nat) :=
  (y = 1 ∨ (2 ≤ y ∧ oldLog (y-1) < oldLog y)) ∧
  ∃ v, v ≤ y ∧ succRel x v ∧
  ∃ d, d ≤ y ∧ addRel (oldLog v) (oldLog v) d ∧ mult d d (oldLog y)

theorem strictOne (x : Nat) : x+1 ≤ growth 1 x := by
  by_cases a : 2 ≤ x
  · exact Nat.le_trans (sqStrict a) (squareLower 1 x)
  rcases (show x = 0 ∨ x = 1 by omega) with e|e
  · subst x; rw [growth]; exact Nat.pow_pos (by decide)
  · subst x
    have a : 1 ≤ (1+1 : Nat).log2 := (Nat.le_log2 (by decide)).mpr (by decide)
    rw [growth,growth]
    exact Nat.pow_le_pow_of_le (by decide : 1 < 2)
      (show 1 ≤ _ from Nat.mul_pos (by omega) (by omega))

theorem oldGraph_iff (x y : Nat) :
    oldGraph x y ↔ graph Nat.log2 1 x y := by
  simp only [oldGraph, oldLog_eq, succ_iff, add_iff, graph, Nat.two_mul]
  constructor
  · rintro ⟨h,v,_,rfl,d,_,rfl,e⟩
    exact ⟨h,e⟩
  · rintro ⟨h,e⟩
    have g : graph Nat.log2 1 x y := by
      simp only [graph,Nat.two_mul]; exact ⟨h,e⟩
    have u := (graph_iff 1 x y).1 g
    refine ⟨h,x+1,u.symm ▸ strictOne x,rfl,_,?_,rfl,e⟩
    rw [mult_iff] at e
    have a := Nat.log2_le_self y
    generalize (x+1).log2 + (x+1).log2 = d at *
    have b : d ≤ d*d := by
      by_cases l : d = 0
      · omega
      exact Nat.le_mul_of_pos_right _ (by omega)
    omega

theorem oldFits : Fits (· ≤ ·) (square 1) oldGraph 4 := by
  intro x w c
  obtain ⟨y,hy,g⟩ := fits 1 x w c
  exact ⟨y,hy,(oldGraph_iff x y).mpr g⟩

theorem oldUnique (x y z : Nat) (a : oldGraph x y) (b : oldGraph x z) : y = z :=
  uniqueGraph 1 x y z ((oldGraph_iff _ _).mp a) ((oldGraph_iff _ _).mp b)

theorem oldInstance : Down (· ≤ ·) J₂ ∧ J₂ 2 ∧
    Within J₂ oldGraph ∧ Preserves J₂ oldGraph :=
  successorOnly (ladder 1) difference (fun u => ⟨u+1,by omega⟩)
    bridge oldGraph oldFits oldUnique

def top (x u : Nat) := max 2 (max x u)

theorem top_cases (x u : Nat) : top x u = 2 ∨ top x u = x ∨ top x u = u := by
  unfold top; omega

theorem roomFor (k : Nat) :
    Room (· ≤ ·) top (graph Nat.log2 k) succRel addRel mult := by
  intro x u z h
  have a := squareLower k (top x u)
  rw [← (graph_iff _ _ _).mp h] at a
  have b : 2 ≤ top x u := Nat.le_max_left _ _
  have c : x ≤ top x u := by unfold top; omega
  have d : u ≤ top x u := by unfold top; omega
  have := Nat.mul_le_mul_right (top x u) b
  have := Nat.mul_le_mul c d
  simp only [succ_iff,add_iff,mult_iff]
  exact ⟨fun _ _ => by omega,⟨x+u,by omega,rfl⟩,x*u,by omega,rfl⟩

theorem oldRoom : Room (· ≤ ·) top oldGraph succRel addRel mult :=
  fun x u z g => roomFor 1 x u z ((oldGraph_iff _ _).mp g)

theorem oldArithmetic :
    Preserves J₂ succRel ∧ BinaryWithin J₂ addRel ∧ BinaryWithin J₂ mult :=
  arithmetic oldInstance.1 oldInstance.2.1 oldInstance.2.2.1 top_cases oldRoom

theorem oldNumerals (n : Nat) : J₂ n :=
  numerals oldInstance.1 oldInstance.2.1 oldArithmetic.1 id (by decide)
    (fun i => (succ_iff i _).mpr rfl) n

end Standard
