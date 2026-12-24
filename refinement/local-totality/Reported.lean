/-
A proof number is an ordinary word. A nonempty word must start with
a set bit at the reported top position. A strict overestimate therefore
prevents acceptance, independent of any other syntax tests.
-/
import Guarded
set_option autoImplicit false
namespace Reported
open Guarded CountLog

def bit (p i : Nat) := count p i < count p (i+1)

theorem bit_iff (p i : Nat) : bit p i ↔ p / 2^i % 2 = 1 := by
  induction i generalizing p with
  | zero => rw [bit,count,count,count]; simp; omega
  | succ i ih =>
    have h : bit p (i+1) ↔ bit (p/2) i := by
      rw [bit,count,count,bit]; omega
    rw [h,ih,Nat.div_div_eq_div_mul,Nat.pow_succ,Nat.mul_comm 2]

theorem above {p i : Nat} (h : p.log2 < i) : ¬bit p i := by
  have l : p < 2^i := Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_of_le (by decide) h)
  rw [bit_iff,Nat.div_eq_of_lt l]
  decide

theorem top {p : Nat} (h : 0 < p) : bit p p.log2 := by
  have a := Nat.log2_self_le (Nat.ne_of_gt h)
  have b := Nat.lt_log2_self (n:=p)
  rw [Nat.pow_succ] at b
  have pos := Nat.two_pow_pos p.log2
  have l : 1 ≤ p / 2^p.log2 := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have u : p / 2^p.log2 < 2 := (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
  rw [bit_iff]; omega

def shifted (c n : Nat) :=
  if n < c then n.log2 else 2*((n.log2+1)/2)+1

theorem order (c x y : Nat) (h : x ≤ y) : shifted c x ≤ shifted c y := by
  have := le_log_mono h
  unfold shifted
  split <;> split <;> omega

theorem lower (c x : Nat) : x.log2 ≤ shifted c x := by unfold shifted; split <;> omega

theorem strict {c p : Nat} (h : c ≤ p) : p.log2 < shifted c p := by
  rw [shifted,if_neg (by omega)]; omega

theorem twoExtra (x : Nat) (h : 4 ≤ x) : x.log2+2 ≤ x := by
  suffices x < 2^(x-1) by
    have b := (Nat.log2_lt (by omega : x ≠ 0)).mpr this
    omega
  induction x with
  | zero => omega
  | succ n ih =>
    by_cases b : 4 ≤ n
    · have l := ih b
      rw [show n+1-1 = n-1+1 by omega,Nat.pow_succ]
      omega
    · rw [show n = 3 by omega]; decide

theorem small {c : Nat} (hc : 4 ≤ c) (x : Nat) : shifted c x ≤ x := by
  have := Nat.log2_le_self x
  unfold shifted
  split
  · assumption
  · have := twoExtra x (by omega); omega

-- 'C' performs the six-bit grammar check at the length supplied to it.
def tree (C : Check) (L : Length) (a p : Nat) :=
  a ≤ p ∧ 0 < p ∧ bit p (L p) ∧ C a p (L p + 1)

theorem survives {C : Check} {a p c : Nat} :
    tree C (shifted c) a p ↔ p < c ∧ tree C Nat.log2 a p := by
  by_cases b : p < c
  · simp [tree,shifted,b]
  exact ⟨fun h => False.elim (above (strict (by omega : c ≤ p)) h.2.2.1),
    fun h => False.elim (b h.1)⟩

theorem width (C : Check) (a p : Nat) :
    tree C Nat.log2 a p ↔ a ≤ p ∧ 0 < p ∧ C a p (p.log2+1) :=
  ⟨fun h => ⟨h.1,h.2.1,h.2.2.2⟩,fun h => ⟨h.1,h.2.1,top h.2.1,h.2.2⟩⟩

theorem growthAbove (c : Nat) (k x y : Nat) (hx : 2 ≤ x)
    (g : Standard.graph (shifted c) k x y) : x < y := by
  apply MissingValue.above (order c) _ k x y hx g
  intro t ht
  exact Nat.le_trans ((Nat.le_log2 (by omega)).mpr (by show 2 ≤ t+1; omega))
    (lower c _)

theorem noOutput (k c : Nat) (hc : 4 ≤ c) (y : Nat) :
    ¬Standard.graph (shifted c) (k+1) (2^c-1) y := by
  intro g
  rw [Standard.graph,Nat.sub_add_cancel (Nat.pow_pos (by decide))] at g
  have l := lower c (2^c)
  rw [Nat.log2_two_pow] at l
  have hi := growthAbove c _ _ _ (by omega) g.2
  have u : c < shifted c y := by omega
  have big : c < y := Nat.lt_of_lt_of_le u (small hc _)
  have odd : shifted c y % 2 = 1 := by
    rw [shifted,if_neg (by omega)]; omega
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
    rw [shifted,shifted,if_neg (by omega),if_neg (by omega)] at e
    have j := (Standard.jump z).mp (Or.inr ⟨by omega,by omega⟩)
    cases f : z.log2 with
    | zero => rw [f,Nat.pow_zero] at j; omega
    | succ n => rw [f,Nat.pow_succ] at j; omega

theorem even (b m : Nat) (h : m % 2 = 0) :
    ∃ t, bitWidth (shifted (2^(2*b))) t = m := by
  by_cases z : m = 0
  · exact ⟨0,by simp [bitWidth,z]⟩
  by_cases t : m-1 < 2*b
  · have l := Nat.pow_lt_pow_of_lt (by decide : 1 < 2) t
    refine ⟨2^(m-1),?_⟩
    rw [bitWidth,if_neg (Nat.ne_of_gt (Nat.two_pow_pos _)),shifted,if_pos l,Nat.log2_two_pow]
    omega
  · have u := Nat.pow_le_pow_of_le (by decide : 1 < 2) (show 2*b ≤ m-2 by omega)
    refine ⟨2^(m-2),?_⟩
    rw [bitWidth,if_neg (Nat.ne_of_gt (Nat.two_pow_pos _)),shifted,
      if_neg (Nat.not_lt_of_le u),Nat.log2_two_pow]
    omega

theorem second_all (b x : Nat) :
    Quotients.second (· - ·) (Standard.exactTest id)
      (Standard.exactTest (bitWidth (shifted (2^(2*b))))) x := by
  have dense : ∀ v, ∃ t, bitWidth (shifted (2^(2*b))) t = v ∨
      bitWidth (shifted (2^(2*b))) t = v+1 := by
    intro v
    by_cases e : v % 2 = 0
    · obtain ⟨t,ht⟩ := even b v e
      exact ⟨t,.inl ht⟩
    obtain ⟨t,ht⟩ := even b (v+1) (by omega)
    exact ⟨t,.inr ht⟩
  refine ⟨MissingValue.first_all x,?_⟩
  intro u
  obtain ⟨z,hz⟩ := MissingValue.quotient dense x u
  exact ⟨z,fun _ => ⟨MissingValue.first_all z,hz⟩⟩

end Reported
