/-
The two growth conventions on Willard 2001, p. 45. Omega_1 means
different levels in the two recurrences. For the first we explicitly
allow the recursion step at i = 0. The second is extended at 0 by 1.
-/
import OldLanguage
set_option autoImplicit false
namespace Conventions
open Thinning Standard Quotients

def isPower (y : Nat) := y = 1 ∨ (2 ≤ y ∧ oldLog (y-1) < oldLog y)

def hp : Nat → Nat → Nat
  | 0, x => 2*x
  | k+1, x => if x = 0 then 0 else 2^(hp k x.log2)

def hpGraph : Nat → Nat → Nat → Prop
  | 0, x, y => addRel x x y
  | k+1, x, y => (x = 0 ∧ y = 0) ∨
      (x ≠ 0 ∧ isPower y ∧ hpGraph k (oldLog x) (oldLog y))

theorem hp_iff (k x y : Nat) : hpGraph k x y ↔ y = hp k x := by
  induction k generalizing x y with
  | zero => simp only [hpGraph,hp,add_iff,Nat.two_mul]
  | succ k ih =>
    simp only [hpGraph,hp,isPower,oldLog_eq,ih,jump]
    by_cases z : x = 0
    · simp [z]
    simp only [ne_eq,z,false_and,false_or,not_false_eq_true,true_and,if_neg]
    constructor
    · rintro ⟨a,b⟩
      exact a.trans (congrArg (fun t : Nat => 2^t) b)
    · intro e
      rw [e,Nat.log2_two_pow]; exact ⟨rfl,rfl⟩

theorem hp1Bound (x : Nat) : hp 1 x ≤ x*x := by
  by_cases z : x = 0
  · simp [hp,z]
  have a := Nat.log2_self_le z
  rw [hp,if_neg z,hp,Nat.two_mul,Nat.pow_add]
  exact Nat.mul_le_mul a a

theorem hp2Bound (x : Nat) : hp 2 x ≤ growth 1 x := by
  by_cases z : x = 0
  · simp [hp,z]
  have a : x.log2 ≤ (x+1).log2 := (Nat.le_log2 (by omega)).mpr
    (Nat.le_trans (Nat.log2_self_le z) (Nat.le_succ _))
  have b : x.log2 ≤ 2*(x+1).log2 := by omega
  rw [hp,if_neg z,growth,growth]
  exact Nat.pow_le_pow_of_le (by decide) (Nat.le_trans (hp1Bound _) (Nat.mul_le_mul b b))

-- Model of the floor-root primitive on p. 9.
def rootAux (n d : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => if (k+1)^d ≤ n then k+1 else rootAux n d k

def root (n d : Nat) := if d = 0 then n else rootAux n d n

theorem rootAux_spec (n d : Nat) (hd : 0 < d) (k : Nat) :
    rootAux n d k ≤ k ∧ (rootAux n d k)^d ≤ n ∧
    ∀ t, t ≤ k → t^d ≤ n → t ≤ rootAux n d k := by
  induction k with
  | zero =>
    rw [rootAux,Nat.zero_pow hd]
    exact ⟨Nat.le_refl _,Nat.zero_le _,fun _ h _ => h⟩
  | succ k ih =>
    rw [rootAux]
    split
    · rename_i h; exact ⟨Nat.le_refl _,h,fun _ a _ => a⟩
    · rename_i h
      refine ⟨Nat.le_succ_of_le ih.1,ih.2.1,?_⟩
      intro t a b
      have : t ≠ k+1 := by intro e; rw [e] at b; contradiction
      exact ih.2.2 t (by omega) b

theorem root_spec (n d t : Nat) (hd : 0 < d) : t ≤ root n d ↔ t^d ≤ n := by
  rw [root,if_neg (Nat.ne_of_gt hd)]
  have a := rootAux_spec n d hd n
  constructor
  · exact fun q => Nat.le_trans (Nat.pow_le_pow_left q _) a.2.1
  · intro h
    by_cases z : t = 0
    · subst t; exact Nat.zero_le _
    have p := Nat.pow_le_pow_right (show t > 0 by omega) (show 1 ≤ d from hd)
    rw [Nat.pow_one] at p
    exact a.2.2 t (Nat.le_trans p h) h

-- The Wilkie-Paris level 1 operation. For d > 0 and x > 0 the first
-- y where floorRoot(y,d) reaches x is the exact power x^d.
def wp (x : Nat) := x^x.log2

def wpGraph (x y : Nat) :=
  (oldLog x = 0 ∧ y = 1) ∨
  (0 < oldLog x ∧ x ≤ root y (oldLog x) ∧ ¬x ≤ root (y-1) (oldLog x))

theorem wp_iff (x y : Nat) : wpGraph x y ↔ y = wp x := by
  simp only [wpGraph,wp,oldLog_eq]
  by_cases d : x.log2 = 0
  · simp [d]
  have h : 0 < x.log2 := by omega
  rw [root_spec _ _ _ h, root_spec _ _ _ h]
  have hx := Nat.log2_le_self x
  have pos := Nat.pow_pos (n:=x.log2) (show x > 0 by omega)
  omega

theorem wpBound (x : Nat) : wp x ≤ growth 1 x := by
  by_cases z : x = 0
  · have h := Nat.log2_le_self 0
    rw [wp,z,show (0 : Nat).log2 = 0 by omega,Nat.pow_zero,growth]
    exact Nat.pow_pos (by decide)
  have p : 1 ≤ (x+1).log2 := (Nat.le_log2 (by omega)).mpr (by show 2 ≤ x+1; omega)
  have a : x.log2 ≤ (x+1).log2 := (Nat.le_log2 (by omega)).mpr
    (Nat.le_trans (Nat.log2_self_le z) (Nat.le_succ _))
  have b := Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_log2_self (n:=x))) x.log2
  rw [← Nat.pow_mul] at b
  rw [wp,growth,growth]
  exact Nat.le_trans b (Nat.pow_le_pow_of_le (by decide) (Nat.mul_le_mul (by omega) (by omega)))

-- Each of the next two facts is a universal bounded-matrix sentence
-- in the older language after expanding the three graphs.
theorem hpRoom (x w : Nat) (g : oldGraph x w) : ∃ y, y ≤ w ∧ hpGraph 2 x y := by
  rw [(graph_iff 1 _ _).mp ((oldGraph_iff _ _).mp g)]
  exact ⟨hp 2 x,hp2Bound x,(hp_iff _ _ _).mpr rfl⟩

theorem wpRoom (x w : Nat) (g : oldGraph x w) : ∃ y, y ≤ w ∧ wpGraph x y := by
  rw [(graph_iff 1 _ _).mp ((oldGraph_iff _ _).mp g)]
  exact ⟨wp x,wpBound x,(wp_iff _ _).mpr rfl⟩

theorem smaller {U : Type} {le G R : Rel U} {P : SetP U}
    (d : Down le P) (g : Within P G) (h : ∀ x w, G x w → ∃ y, le y w ∧ R x y) :
    Within P R := by
  intro x hx
  obtain ⟨w,hw,e⟩ := g x hx
  obtain ⟨y,hy,r⟩ := h x w e
  exact ⟨y,d w y hw hy,r⟩

theorem omegaOne : Within J₂ (hpGraph 2) ∧ Within J₂ wpGraph :=
  ⟨smaller oldInstance.1 oldInstance.2.2.1 hpRoom,
   smaller oldInstance.1 oldInstance.2.2.1 wpRoom⟩

end Conventions
