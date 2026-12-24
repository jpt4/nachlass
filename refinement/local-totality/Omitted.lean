/-
Algebra behind omitted-heights.txt. The scalars are the rationals,
G the signed integers in the extension. Use only the displayed
group laws. The existence of the nonstandard structure, choice of
directions and linear functionals, and order estimates are in prose.
-/
import BinaryQuotients
set_option autoImplicit false
namespace Omitted

class Group (G : Type) extends Add G, Neg G, Zero G where
  assoc : ∀ x y z : G, (x+y)+z = x+(y+z)
  comm : ∀ x y : G, x+y = y+x
  right : ∀ x : G, x+0 = x
  inv : ∀ x : G, x + -x = 0
  twice : ∀ x : G, - -x = x

variable {G Q : Type} [Group G] [Group Q]

structure Columns (G Q : Type) [Group G] [Group Q] where
  v : Nat → Q → G
  l : Nat → G → Q
  F : G → G
  vZero : ∀ i, v i 0 = 0
  vNeg : ∀ i q, v i (-q) = -v i q
  linear : ∀ i x y, l i (x+y) = l i x + l i y
  basis : ∀ i j q, l i (v j q) = if i = j then q else 0
  finite : ∀ x, ∃ n, ∀ i, n ≤ i → l i x = 0
  add : ∀ x y, F (x+y) = F x + F y
  neg : ∀ x, F (-x) = -F x
  first : ∀ x, l 0 (F x) = l 0 x
  step : ∀ x i, l (i+1) (F x) = l (i+1) x + l i x
  fixed : ∀ x, (∀ i, l i x = 0) → F x = x
  carry : ∀ i q, F (v i q) = v i q + v (i+1) q

open Group

theorem remove (x y z : G) : x + y + z + -y = x + z := by
  rw [assoc,comm z,← assoc,assoc x y,inv,right]

namespace Columns
variable (c : Columns G Q)

-- Every individual nonzero coordinate direction is missed.
theorem omitted (j : Nat) {q : Q} (hq : q ≠ 0) (x : G) : c.F x ≠ c.v j q := by
  intro e
  have low (i : Nat) (h : i < j) : c.l i x = 0 := by
    have b (u : Nat) (a : u < j) : c.l u (c.F x) = 0 := by
      rw [e,c.basis,if_neg (by omega)]
    induction i with
    | zero => rw [← c.first]; exact b 0 h
    | succ i ih =>
      have a := b (i+1) h
      rw [c.step,ih (by omega),right] at a
      exact a
  have center : c.l j x = q := by
    have a := congrArg (c.l j) e
    rw [c.basis,if_pos rfl] at a
    cases j with
    | zero => rw [c.first] at a; exact a
    | succ j =>
      rw [c.step,low j (by omega),right] at a
      exact a
  have tail (i : Nat) : c.l (j+i) x ≠ 0 := by
    induction i with
    | zero => exact center ▸ hq
    | succ i ih =>
      intro h
      have a : c.l (j+i+1) (c.F x) = 0 := by rw [e,c.basis,if_neg (by omega)]
      change c.l (j+i+1) x = 0 at h
      rw [c.step,h,comm,right] at a
      exact ih a
  obtain ⟨n,h⟩ := c.finite x
  exact tail n (h _ (by omega))

-- Each coset of the image has a representative on the first
-- coordinate line. Eliminate the highest coordinate at each step.
theorem reduce (n : Nat) (x : G) (s : ∀ i, n ≤ i → c.l i x = 0) :
    ∃ z q, c.F z = x + c.v 0 q := by
  induction n generalizing x with
  | zero =>
    exact ⟨x,0,by rw [c.vZero,right,c.fixed x (fun i => s i (by omega))]⟩
  | succ n ih =>
    cases n with
    | zero =>
      refine ⟨x + c.v 0 (-(c.l 0 x)),_,c.fixed _ ?_⟩
      intro i
      rw [c.linear,c.basis]
      split
      · subst i; exact inv _
      · rw [right]; exact s _ (by omega)
    | succ n =>
      let b := c.v n (-(c.l (n+1) x))
      have h (i : Nat) (hi : n+1 ≤ i) : c.l i (x+c.F b) = 0 := by
        rw [c.linear,c.carry,c.linear,c.basis,c.basis,if_neg (by omega : i ≠ n)]
        split
        · subst i; rw [comm (0:Q),right,inv]
        · rw [right,right]; exact s _ (by omega)
      obtain ⟨z,q,a⟩ := ih _ h
      exact ⟨z + -b,q,by rw [c.add,c.neg,a,remove]⟩

-- Translate the correction from one line to the next. Its sign
-- alternates. This is the elimination version of the kernel proof.
theorem move {x : G} {i : Nat} {q : Q} (h : ∃ z, c.F z = x + c.v i q) :
    ∃ z, c.F z = x + c.v (i+1) (-q) := by
  obtain ⟨z,e⟩ := h
  refine ⟨z + c.v i (-q),?_⟩
  rw [c.add,e,c.carry,c.vNeg i,← assoc,assoc x,inv,right]

theorem signs (x : G) : ∃ q, ∀ n : Nat,
    (∃ z, c.F z = x + c.v (2*n) q) ∧ (∃ z, c.F z = x + c.v (2*n+1) (-q)) := by
  obtain ⟨m,h⟩ := c.finite x
  obtain ⟨z,q,e⟩ := c.reduce m x h
  refine ⟨q,?_⟩
  intro n
  induction n with
  | zero => exact ⟨⟨z,e⟩,c.move ⟨z,e⟩⟩
  | succ n ih =>
    have v := c.move ih.2
    rw [twice,show 2*n+1+1 = 2*(n+1) by omega] at v
    exact ⟨v,c.move v⟩

-- 'small t' in the application means 0 ≤ t < d. The descending
-- directions eventually satisfy this bound with one of the two signs.
theorem interval (x : G) (small : G → Prop) (zero : small 0)
    (tiny : ∀ q : Q, q ≠ 0 → ∃ n : Nat, small (c.v (2*n) q) ∨
      small (c.v (2*n+1) (-q))) :
    ∃ z t, small t ∧ c.F z = x + t := by
  obtain ⟨q,h⟩ := c.signs x
  by_cases b : q = 0
  · subst q
    obtain ⟨z,a⟩ := (h 0).1
    rw [c.vZero] at a
    exact ⟨z,0,zero,a⟩
  obtain ⟨i,e|e⟩ := tiny q b
  · obtain ⟨z,a⟩ := (h i).1
    exact ⟨z,_,e,a⟩
  · obtain ⟨z,a⟩ := (h i).2
    exact ⟨z,_,e,a⟩

end Columns
end Omitted

namespace Omitted
open Elementary Thinning
variable {G Q U : Type} [Group G] [Group Q]
  {d : Data U} {q : Quo d} {c : Columns G Q}

-- 'cast' includes a natural in the signed group, and 'small u t'
-- means that t lies in [0,u). For a standard positive divisor u
-- multiplication by u preserves the image. For an infinite one
-- the directions have arbitrarily small positive representatives.
structure Interpretation (q : Quo d) (c : Columns G Q) where
  cast : U → G
  small : U → G → Prop
  prod : ∀ m u, ∃ p, d.M m u p
  log : ∀ x, ∃ z, cast (d.L x) = c.F z
  width : ∀ x, ∃ z, cast (q.bits x) = c.F z
  realize : ∀ a z, cast a = c.F z → ∃ w, q.bits w = a
  extend : ∀ p u t, small u t → ∃ a, cast a = cast p + t
  interval : ∀ m u p t a, d.pos u → d.M m u p → small u t →
    cast a = cast p + t → m = q.div a u
  zero : ∀ u, d.pos u → small u 0
  cases : ∀ u, d.pos u →
    (∀ m p z, d.M m u p → cast m = c.F z → ∃ v, cast p = c.F v) ∨
    (∀ b : Q, b ≠ 0 → ∃ n : Nat, small u (c.v (2*n) b) ∨ small u (c.v (2*n+1) (-b)))

namespace Interpretation
variable (s : Interpretation q c) (r : d.Rules)
include s r

theorem quotient (x y : U) : ∃ w, q.bits x = q.div (q.bits w) (q.bits y) := by
  rcases r.zero (q.bits y) with z|h
  · exact ⟨x,by rw [z,q.byZero]⟩
  obtain ⟨p,m⟩ := s.prod (q.bits x) (q.bits y)
  rcases s.cases _ h with f|g
  · obtain ⟨v,e⟩ := s.width x
    obtain ⟨u,a⟩ := f _ _ _ m e
    obtain ⟨w,b⟩ := s.realize _ _ a
    exact ⟨w,by rw [b]; exact q.fromProd h m⟩
  obtain ⟨z,t,sm,e⟩ := c.interval (s.cast p) _ (s.zero _ h) g
  obtain ⟨a,l⟩ := s.extend p _ t sm
  obtain ⟨w,b⟩ := s.realize a z (l.trans e.symm)
  exact ⟨w,by rw [b]; exact s.interval _ _ _ _ _ h m sm l⟩

theorem second (x : U) : q.J (fun _ => True) 1 x := by
  have all (y : U) : q.J (fun _ => True) 0 y := by
    refine ⟨trivial,?_⟩
    intro u
    rcases r.zero u with z|h
    · subst u
      exact ⟨y,fun _ => ⟨trivial,(q.byZero _).symm⟩⟩
    obtain ⟨p,m⟩ := s.prod y u
    exact ⟨p,fun _ => ⟨trivial,q.fromProd h m⟩⟩
  refine ⟨all x,?_⟩
  intro y
  obtain ⟨w,b⟩ := s.quotient r x y
  exact ⟨w,fun _ => ⟨all w,b⟩⟩

omit r in
theorem noHeight {p : U} {i : Nat} {b : Q} (hb : b ≠ 0)
    (e : s.cast p = c.v i b) (y : U) : d.L y ≠ p := by
  intro h
  obtain ⟨z,u⟩ := s.log y
  exact c.omitted i hb z (u.symm.trans ((congrArg s.cast h).trans e))

theorem separation (x : U) {b : Q} (hb : b ≠ 0)
    (square : ∀ p, d.M (d.twice (d.L (d.s x))) (d.twice (d.L (d.s x))) p →
      s.cast p = c.v 0 b) :
    (∀ u, q.J (fun _ => True) 1 u) ∧ (∀ y, ¬d.graph 1 x y) ∧
      Within (q.J d.start 1) (d.graph 1) ∧ ¬q.J d.start 1 x := by
  have no (y : U) (g : d.graph 1 x y) : False := s.noHeight hb (square _ g.2) y rfl
  have t := (q.localOn r r.startRegion 1).2.1
  refine ⟨s.second r,no,t,?_⟩
  intro h
  obtain ⟨y,_,g⟩ := t x h
  exact no y g

theorem startEq (finite : SetP U) (a : d.Additive finite)
    (base : ∀ x, finite x → d.pos x → d.rangeAt x ∧ d.exactAt x)
    (large : ∀ x, ¬finite x → ∃ p i b, d.le p (d.L x) ∧ b ≠ 0 ∧ s.cast p = c.v i b)
    (x : U) : d.start x ↔ finite x := by
  have iffGood (u : U) : d.good u ↔ finite u := by
    constructor
    · intro h
      apply Classical.byContradiction
      intro l
      rcases r.zero u with z|p
      · exact l (a.down _ _ a.one (by rw [z]; exact r.bottom _))
      obtain ⟨v,i,b,hv,hb,e⟩ := large u l
      obtain ⟨y,_,_,eqn⟩ := (h u (r.refl _) p).1 v hv
      exact s.noHeight hb e y eqn
    · exact fun h y e => base y (a.down _ _ h e)
  exact ⟨fun h => (iffGood x).mp h.1,fun h =>
    ⟨(iffGood x).mpr h,fun u hu => (iffGood _).mpr (a.add h ((iffGood u).mp hu))⟩⟩

end Interpretation
end Omitted
