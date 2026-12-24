/-
A log-free bounded definition of the floor logarithm, using Count.
It makes it possible to compare two representations in one basis.
-/
import Thinning
set_option autoImplicit false

namespace CountLog

-- Number of ones in the rightmost j positions of t.
def count : Nat → Nat → Nat
  | _, 0 => 0
  | t, j+1 => count (t/2) j + t%2

theorem few (t j : Nat) : 2^(count t j) ≤ t+1 := by
  induction j generalizing t with
  | zero => simp [count]
  | succ j ih =>
    rw [count,Nat.pow_add]
    have a := ih (t/2)
    rcases (show t%2 = 0 ∨ t%2 = 1 by omega) with h|h <;>
      rw [h] <;> simp only [Nat.pow_zero,Nat.pow_one] <;> omega

theorem ones (j m : Nat) (hm : m ≤ j) : count (2^m-1) j = m := by
  induction j generalizing m with
  | zero =>
    have : m = 0 := by omega
    simp [this,count]
  | succ j ih =>
    cases m with
    | zero =>
      rw [Nat.pow_zero,Nat.sub_self,count]
      exact ih 0 (by omega)
    | succ m =>
      have p := Nat.pow_pos (n:=m) (by decide : 0 < 2)
      rw [count,Nat.pow_succ,show (2^m*2-1)/2 = 2^m-1 by omega,
        show (2^m*2-1)%2 = 1 by omega,ih m (by omega)]

def defines (x v : Nat) :=
  (x = 0 ∧ v = 0) ∨ (0 < x ∧
     (∃ t, t ≤ x-1 ∧ v = count t t) ∧ ∀ u, u ≤ x-1 → count u u ≤ v)

theorem maximum {x : Nat} (a : 0 < x) :
    (∃ t, t ≤ x-1 ∧ x.log2 = count t t) ∧ ∀ u, u ≤ x-1 → count u u ≤ x.log2 := by
  have l := Nat.log2_self_le (Nat.ne_of_gt a)
  have t := Nat.lt_two_pow_self (n:=x.log2)
  refine ⟨⟨2^x.log2 - 1,Nat.sub_le_sub_right l _,(ones _ _ (by omega)).symm⟩,?_⟩
  intro u hu
  exact (Nat.le_log2 (Nat.ne_of_gt a)).mpr (Nat.le_trans (few u u) (by omega))

theorem defines_iff (x v : Nat) : defines x v ↔ v = x.log2 := by
  by_cases z : x = 0
  · subst x
    have h := Nat.log2_le_self 0
    simp [defines,show (0 : Nat).log2 = 0 by omega]
  have pos : 0 < x := by omega
  constructor
  · rintro (⟨a,_⟩ | ⟨_,⟨t,ht,b⟩,d⟩)
    · contradiction
    obtain ⟨⟨u,hu,r⟩,s⟩ := maximum pos
    have := s t ht
    have := d u hu
    omega
  · intro e
    rw [e]
    exact Or.inr ⟨pos,maximum pos⟩

theorem bounded (x : Nat) : ∃ v, v ≤ x ∧ defines x v ∧ ∀ w, defines x w → w = v :=
  ⟨x.log2,Nat.log2_le_self x,(defines_iff _ _).mpr rfl,fun _ => (defines_iff _ _).mp⟩
end CountLog
