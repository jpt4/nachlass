/-
Exact quotient cuts without the extraction law (E). The start
may be the smaller region of Elementary.lean. With the two
universal facts about jumps it may be the whole domain.
-/
import Iterated
import Elementary
set_option autoImplicit false
namespace Elementary
open Thinning
variable {U : Type}

-- Slanted division is the given operation. Length can be introduced
-- by a two-case definition, then eliminated.
structure Quo (d : Data U) where
  div : U → U → U
  bits : U → U
  zero : bits d.z = d.z
  length : ∀ {x}, d.pos x → bits x = d.s (d.L x)
  prev : ∀ {x}, d.pos x → d.s (d.pred x) = x
  byZero : ∀ x, div x d.z = x
  timesZero : ∀ x, d.M x d.z d.z
  fromProd : ∀ {x u p}, d.pos u → d.M x u p → x = div p u
  toProd : ∀ {x u z}, d.pos u → x = div z u → ∃ p, d.le p z ∧ d.M x u p

namespace Quo
variable {d : Data U} (q : Quo d)
def coord : Nat → U → U
  | 0 => id
  | j+1 => fun x => coord j (q.bits x)
def test (j : Nat) (x u z : U) := q.coord j x = q.div (q.coord j z) (q.coord j u)
def J (A : SetP U) := Iterated.tests A q.test

variable (r : d.Rules) {A P Q : SetP U}
include r

theorem same (a : d.Additive Q) (x : U) : Q (q.bits x) ↔ Q (d.L x) := by
  rcases r.zero x with e|p
  · rw [e,q.zero,r.logZero]
  rw [q.length p]
  exact ⟨fun h => a.down _ _ h (r.up _),fun h => a.add h a.one⟩

theorem image (a : d.Region P) (c : d.Closed P) (e : U) :
    d.scale P e ↔ ∃ x, P x ∧ q.bits x = e := by
  constructor
  · intro h
    rcases r.zero e with t|p
    · exact ⟨_,a.down _ _ a.one (r.bottom _),q.zero.trans t.symm⟩
    have b := r.up (d.pred e)
    rw [q.prev p] at b
    obtain ⟨w,hw,pw,t⟩ := r.scaleDown a _ _ h b
    exact ⟨w,hw,by rw [q.length pw,t,q.prev p]⟩
  · rintro ⟨x,hx,rfl⟩
    apply (q.same r (r.scaleRegion a c).toAdditive x).mpr
    rcases r.zero x with e|p
    · exact ⟨d.o,a.one,r.onePos,by rw [e,r.logZero,r.logOne]⟩
    exact ⟨x,hx,p,rfl⟩

theorem unscaled (a : d.Additive A) (x : U) :
    Thin A (q.test 0) x ↔ d.core A x := by
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    intro u hu
    rcases r.zero u with e|p
    · rw [e]; exact ⟨_,a.down _ _ a.one (r.bottom _),q.timesZero _⟩
    obtain ⟨z,hz,v⟩ := h.2 u hu
    obtain ⟨y,b,m⟩ := q.toProd p (show x = q.div z u from v)
    exact ⟨y,a.down _ _ hz b,m⟩
  · intro h
    refine ⟨h.1,?_⟩
    intro u hu
    rcases r.zero u with e|p
    · rw [e]; exact ⟨x,h.1,(q.byZero x).symm⟩
    obtain ⟨y,hy,m⟩ := h.2 u hu
    exact ⟨y,hy,q.fromProd p m⟩

omit r in
theorem factor (e : ∀ u, Q u ↔ ∃ y, P y ∧ q.bits y = u) (j : Nat) (x : U) :
    Thin P (q.test (j+1)) x ↔ P x ∧ Thin Q (q.test j) (q.bits x) := by
  constructor
  · intro h
    refine ⟨h.1,(e _).mpr ⟨x,h.1,rfl⟩,?_⟩
    intro u hu
    obtain ⟨y,hy,rfl⟩ := (e _).mp hu
    obtain ⟨z,hz,t⟩ := h.2 y hy
    exact ⟨_,(e _).mpr ⟨z,hz,rfl⟩,t⟩
  · rintro ⟨hx,h⟩
    refine ⟨hx,?_⟩
    intro y hy
    obtain ⟨v,hv,t⟩ := h.2 _ ((e _).mpr ⟨y,hy,rfl⟩)
    obtain ⟨z,hz,rfl⟩ := (e _).mp hv
    exact ⟨z,hz,t⟩

theorem shifted (a : d.Region A) (j : Nat) (x : U) :
    d.cut A (j+1) x ↔ d.core A x ∧ d.cut (d.scale (d.core A)) j (q.bits x) := by
  have b := r.scaleRegion (r.restrict a) (r.closed a.toAdditive)
  exact and_congr_right fun _ => (q.same r (r.levels b j).closed.toAdditive x).symm

theorem onto (a : d.Region A) (j : Nat) (e : U) :
    d.cut (d.scale (d.core A)) j e ↔ ∃ x, d.cut A (j+1) x ∧ q.bits x = e := by
  constructor
  · intro h
    have c := r.closed a.toAdditive
    have b := r.scaleRegion (r.restrict a) c
    obtain ⟨x,hx,t⟩ := (q.image r (r.restrict a) c e).mp ((r.levels b j).subset h).1
    exact ⟨x,(q.shifted r a j x).mpr ⟨hx,t.symm ▸ h⟩,t⟩
  · rintro ⟨x,hx,rfl⟩
    exact ((q.shifted r a j x).mp hx).2

theorem next (a : d.Region A) (j : Nat) (x : U) :
    Thin (d.cut A j) (q.test (j+1)) x ↔ d.cut A (j+1) x := by
  induction j generalizing A x with
  | zero =>
    have c := r.closed a.toAdditive
    have b := r.scaleRegion (r.restrict a) c
    rw [q.shifted r a 0,Data.cut,q.factor (q.image r (r.restrict a) c) 0,
      q.unscaled r b.toAdditive]
    rfl
  | succ j ih =>
    have b := r.scaleRegion (r.restrict a) (r.closed a.toAdditive)
    rw [q.factor (q.onto r a j),ih b,q.shifted r a (j+1),q.shifted r a j]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    intro h
    exact ⟨⟨h.1,((ih b _).mpr h.2).1⟩,h.2⟩

theorem identify (a : d.Region A) (j : Nat) (x : U) : q.J A j x ↔ d.cut A j x := by
  induction j generalizing x with
  | zero =>
    exact (Quotients.next_iff (P:=A) (Q:=A) d.t (q.test 0)
      (fun _ => Iff.rfl) x).trans (q.unscaled r a.toAdditive x)
  | succ j ih =>
    exact (Quotients.next_iff d.t (q.test (j+1)) ih x).trans (q.next r a j x)

theorem localOn (a : d.Region A) (j : Nat) :
    d.Closed (q.J A j) ∧ Within (q.J A j) (d.graph j) ∧ Preserves (q.J A j) (d.graph j) := by
  have e : q.J A j = d.cut A j := funext fun x => propext (q.identify r a j x)
  rw [e]
  have h := r.levels a j
  exact ⟨h.closed,h.total,h.preserves⟩

theorem unrestricted (h : ∀ x, d.pos x → d.rangeAt x ∧ d.exactAt x) (j : Nat) :
    let C := q.J (fun _ => True) j
    d.Closed C ∧ Within C (d.graph j) ∧ Preserves C (d.graph j) :=
  q.localOn r ⟨⟨fun _ _ _ _ => trivial,trivial,fun _ _ => trivial⟩,fun _ x _ p => h x p⟩ j

end Quo
end Elementary

namespace Elementary.Numbers
open Standard Thinning
-- Check all the hypotheses for the original conventions, including (9).
noncomputable def ordinary : Data Nat :=
  ⟨(· ≤ ·),0,1,(· + ·),fun x => x-1,Nat.log2,mult⟩

theorem bin {x n : Nat} (px : 1 ≤ x) (b : x+x ≤ n) (u : n ≤ x+x+1) :
    n.log2 = x.log2 + 1 := by
  have h := Nat.log2_self_le (n:=x) (by omega)
  have g := Nat.lt_log2_self (n:=x)
  have a : x.log2+1 ≤ n.log2 := by
    apply (Nat.le_log2 (by omega)).mpr
    rw [Nat.pow_succ]; omega
  have c : n.log2 < x.log2+1+1 := by
    apply (Nat.log2_lt (by omega)).mpr
    rw [Nat.pow_succ]; omega
  omega

theorem rules : ordinary.Rules := by
  constructor <;> simp only [Data.t,Data.pos,Data.s,Data.twice,ordinary,mult_iff]
  all_goals try solve | intros; omega
  · intro a h; exact ⟨(a+1)/2,by omega,by omega,by omega⟩
  · intro x u p m; rw [m,Nat.mul_comm]
  · intro x u p px a b; rw [px]; exact Nat.mul_pos a b
  · intro x y u p e l
    exact ⟨_,by rw [e]; exact Nat.mul_le_mul_right u l,rfl⟩
  · intro x y u p q h g; rw [h,g,Nat.add_mul]
  · intro x y u t v w h g f; rw [f,g,h,Nat.mul_assoc]
  · exact @Nat.log2_two_pow 0
  · exact Nat.log2_le_self
  · intro x y h; exact Iterated.monoLog h
  · intro x p; exact ⟨bin p (by omega) (by omega),bin p (by omega) (by omega)⟩

noncomputable def q : Quo ordinary where
  div := divide
  bits := bits
  zero := rfl
  length := by
    intro x px
    change 1 ≤ x at px
    exact if_neg (show ¬ x = 0 by omega)
  prev := by
    intro x px
    change 1 ≤ x at px
    exact Nat.sub_add_cancel px
  byZero := fun _ => rfl
  timesZero := fun x => (mult_iff _ _ _).mpr (Nat.mul_zero x).symm
  fromProd := by
    intro x u p hu m
    change 1 ≤ u at hu
    rw [(mult_iff _ _ _).mp m,divide,if_neg (by omega),Nat.mul_div_cancel _ hu]
  toProd := by
    intro x u z hu e
    change 1 ≤ u at hu
    rw [divide,if_neg (by omega)] at e
    exact ⟨_,by rw [e]; exact Nat.div_mul_le_self z u,(mult_iff _ _ _).mpr rfl⟩

theorem standardGraph (j x y : Nat) :
    ordinary.graph j x y ↔ graph Nat.log2 j x y := by
  induction j generalizing x y with
  | zero => exact Iff.rfl
  | succ j ih =>
    simp only [Data.graph,graph,ih]
    simp only [Data.jump,Data.t,Data.s,Data.twice,ordinary,Nat.two_mul]
    exact and_congr (by omega) Iff.rfl

theorem usualCoord (j x : Nat) : q.coord j x = Iterated.V j x := by
  have e : ∀ k u, Iterated.V k (bits u) = bits (Iterated.V k u) := by
    intro k
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih => exact fun u => congrArg bits (ih u)
  induction j generalizing x with
  | zero => rfl
  | succ j ih => exact (ih (bits x)).trans (e j x)

theorem usualTests (j : Nat) : q.test j = exactTest (Iterated.V j) := by
  funext x u z
  rw [Quo.test,usualCoord,usualCoord,usualCoord]
  rfl

theorem instanceCheck (j : Nat) :
    ordinary.Closed (q.J ordinary.start j) ∧
    Within (q.J ordinary.start j) (graph Nat.log2 j) ∧
    Preserves (q.J ordinary.start j) (graph Nat.log2 j) := by
  have eqn : graph Nat.log2 j = ordinary.graph j :=
    funext fun x => funext fun y => propext (standardGraph j x y).symm
  rw [eqn]
  exact q.localOn rules rules.startRegion j

end Elementary.Numbers

namespace Elementary.Numbers
open Standard Thinning

theorem logProduct (n u : Nat) (h : 0 < u) : (2^n*u).log2 = n + u.log2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc,Nat.two_mul]
    have p : 1 ≤ 2^n*u := Nat.mul_pos (Nat.two_pow_pos _) h
    rw [bin p (Nat.le_refl _) (Nat.le_succ _),ih]
    omega

theorem jumpFacts (x : Nat) (px : ordinary.pos x) :
    ordinary.rangeAt x ∧ ordinary.exactAt x := by
  change 1 ≤ x at px
  have J (y : Nat) : ordinary.jump y ↔ y = 2^y.log2 := by
    rw [← Standard.jump]
    simp only [Data.jump,Data.t,Data.s,ordinary]
    omega
  constructor
  · intro e h
    change e ≤ x.log2 at h
    exact ⟨2^e,(Nat.le_log2 (by omega)).mp h,(J _).mpr (by rw [Nat.log2_two_pow]),
      Nat.log2_two_pow⟩
  · intro j u p hu m
    have l := logProduct x.log2 u hu
    have h := (mult_iff x u p).mp m
    exact (congrArg Nat.log2 (h.trans (congrArg (· * u) ((J _).mp j)))).trans l

theorem full (j : Nat) :
    ordinary.Closed (Iterated.J (j+1)) ∧
    Within (Iterated.J (j+1)) (graph Nat.log2 j) ∧
    Preserves (Iterated.J (j+1)) (graph Nat.log2 j) := by
  have v : q.test = fun n => exactTest (Iterated.V n) := funext usualTests
  have p : (fun _ : Nat => True) = Quotients.initial (· - ·) :=
    funext fun _ => propext (Quotients.initial_all (add:=(· + ·)) Nat.add_sub_cancel _).symm
  have f : ordinary.graph j = graph Nat.log2 j :=
    funext fun x => funext fun y => propext (standardGraph j x y)
  have h := q.unrestricted rules jumpFacts j
  dsimp only [Quo.J] at h
  rw [v,p,f] at h
  exact h

end Elementary.Numbers
