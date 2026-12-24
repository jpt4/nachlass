/-
Building a working region from elementary binary rules. Multiplication
is a partial relation in the ambient domain. No induction on that
domain, logarithmic range axiom, or product-log axiom is used.
-/
import Thinning
set_option autoImplicit false

namespace Elementary
open Thinning

structure Data (U : Type) where
  le : Rel U
  z : U
  o : U
  add : U → U → U
  pred : U → U
  L : U → U
  M : U → U → U → Prop

namespace Data
variable {U : Type} (d : Data U)

def s (x : U) := d.add x d.o
def twice (x : U) := d.add x x
def t := d.s d.o
def pos (x : U) := d.le d.o x
def jump (x : U) := x = d.o ∨ (d.le d.t x ∧ ¬d.le (d.L x) (d.L (d.pred x)))
def graph : Nat → Rel U
  | 0 => fun x y => d.M x x y
  | j+1 => fun x y => d.jump y ∧ graph j (d.twice (d.L (d.s x))) (d.L y)

-- All arithmetic premises have universal closure with bounded matrix.
-- The last four fields are the only assumptions on the logarithm.
structure Rules : Prop where
  refl : ∀ x, d.le x x
  trans : ∀ {x y z}, d.le x y → d.le y z → d.le x z
  anti : ∀ {x y}, d.le x y → d.le y x → x = y
  linear : ∀ x y, d.le x y ∨ d.le y x
  bottom : ∀ x, d.le d.z x
  zero : ∀ x, x = d.z ∨ d.pos x
  one : ∀ {x}, d.pos x → x = d.o ∨ d.le d.t x
  nonzero : ¬d.pos d.z
  small : ¬d.le d.t d.o
  before : ∀ {x y}, ¬d.le y x → d.le x (d.pred y)
  predS : ∀ x, d.pred (d.s x) = x
  predPos : ∀ {x}, d.le d.t x → d.pos (d.pred x)
  predTwice : ∀ {x}, d.le d.t x → d.pred (d.twice x) = d.s (d.twice (d.pred x))
  belowS : ∀ {x y}, d.le y (d.s x) → d.le y x ∨ y = d.s x
  strict : ∀ x, ¬d.le (d.s x) x
  half : ∀ {a}, d.pos a → ∃ q, d.le q a ∧ d.pos q ∧
    (d.s a = d.twice q ∨ d.s a = d.s (d.twice q))
  addZero : ∀ x, d.add d.z x = x
  addComm : ∀ x y, d.add x y = d.add y x
  addAssoc : ∀ x y u, d.add (d.add x y) u = d.add x (d.add y u)
  addMono : ∀ {x y u v}, d.le x y → d.le u v → d.le (d.add x u) (d.add y v)
  unit : ∀ x, d.M d.o x x
  comm : ∀ {x u p}, d.M x u p → d.M u x p
  unique : ∀ {x u p q}, d.M x u p → d.M x u q → p = q
  positive : ∀ {x u p}, d.M x u p → d.pos x → d.pos u → d.pos p
  lower : ∀ {x y u p}, d.M y u p → d.le x y → ∃ q, d.le q p ∧ d.M x u q
  distr : ∀ {x y u p q}, d.M x u p → d.M y u q → d.M (d.add x y) u (d.add p q)
  assoc : ∀ {x y u t v w}, d.M x y t → d.M y u v → d.M x v w → d.M t u w
  logOne : d.L d.o = d.z
  logSmall : ∀ x, d.le (d.L x) x
  logMono : ∀ {x y}, d.le x y → d.le (d.L x) (d.L y)
  binary : ∀ {x}, d.pos x → d.L (d.twice x) = d.s (d.L x) ∧
    d.L (d.s (d.twice x)) = d.s (d.L x)

def rangeAt (x : U) := ∀ e, d.le e (d.L x) →
  ∃ y, d.le y x ∧ d.jump y ∧ d.L y = e

def exactAt (x : U) := d.jump x → ∀ u p, d.pos u → d.M x u p →
  d.L p = d.add (d.L x) (d.L u)

def good (a : U) := ∀ x, d.le x a → d.pos x → d.rangeAt x ∧ d.exactAt x
def start (x : U) := d.good x ∧ ∀ u, d.good u → d.good (d.add x u)

-- First shrink to obtain addition, then use the same product
-- construction whenever a new region closed under addition is given.
structure Additive (P : SetP U) : Prop where
  down : Down d.le P
  one : P d.o
  add : ∀ {x y}, P x → P y → P (d.add x y)

structure Closed (P : SetP U) extends d.Additive P : Prop where
  prod : ∀ {x y}, P x → P y → ∃ p, P p ∧ d.M x y p

def core (P : SetP U) := Thin P d.M

end Data

namespace Data.Rules
variable {U : Type} {d : Data U} (r : d.Rules)
include r

theorem onePos : d.pos d.o := r.refl _
theorem logZero : d.L d.z = d.z := r.anti (r.logSmall _) (r.bottom _)
theorem so : d.s d.z = d.o := r.addZero _
theorem below {x y : U} (h : ¬d.le y x) : d.le x y :=
  (r.linear x y).resolve_right h

theorem posS (x : U) : d.pos (d.s x) := by
  change d.le d.o (d.add x d.o)
  have a := r.addMono (r.bottom x) (r.refl d.o)
  rw [r.addZero] at a
  exact a

theorem up (x : U) : d.le x (d.s x) := r.below (r.strict _)

theorem nextLog (x : U) : d.le (d.L (d.s x)) (d.s (d.L x)) := by
  rcases r.zero x with e|p
  · rw [e,r.so,r.logZero,r.so,r.logOne]
    exact r.bottom _
  have a : d.le (d.s x) (d.twice x) := r.addMono (r.refl _) p
  have h := r.logMono a
  rw [(r.binary p).1] at h
  exact h

theorem jumpPos {x : U} (h : d.jump x) : d.pos x := by
  rcases h with e|a
  · rw [e]; exact r.onePos
  exact r.trans (r.posS _) a.1

theorem jumpUnique {x y : U} (hx : d.jump x) (hy : d.jump y)
    (eqn : d.L x = d.L y) : x = y := by
  suffices ∀ a b, d.jump a → d.jump b → d.L a = d.L b → d.le b a from
    r.anti (this y x hy hx eqn.symm) (this x y hx hy eqn)
  intro a b ha hb e
  rcases hb with t|v
  · rw [t]; exact r.jumpPos ha
  exact Classical.byContradiction fun z => v.2 (e ▸ r.logMono (r.before z))

theorem functional (j : Nat) {x y z : U} (a : d.graph j x y) (b : d.graph j x z) :
    y = z := by
  induction j generalizing x y z with
  | zero => exact r.unique a b
  | succ j ih => exact r.jumpUnique a.1 b.1 (ih a.2 b.2)

theorem jumpHalf {a : U} (ha : d.pos a) (hj : d.jump (d.s a)) :
    ∃ q, d.le q a ∧ d.pos q ∧ d.s a = d.twice q ∧ d.jump q := by
  have inc : ¬d.le (d.L (d.s a)) (d.L (d.pred (d.s a))) := by
    rcases hj with e|b
    · exact False.elim (r.strict a (by rw [e]; exact ha))
    exact b.2
  obtain ⟨q,hq,pq,e|e⟩ := r.half ha
  · refine ⟨q,hq,pq,e,?_⟩
    rcases r.one pq with u|u
    · exact .inl u
    refine .inr ⟨u,fun h => inc ?_⟩
    rw [e,r.predTwice u,(r.binary pq).1,(r.binary (r.predPos u)).2]
    exact r.addMono h (r.refl _)
  · rw [e,r.predS,(r.binary pq).2,(r.binary pq).1] at inc
    exact False.elim (inc (r.refl _))

theorem goodDown : Down d.le d.good :=
  fun _ _ hx hy x h => hx x (r.trans h hy)

theorem goodZero : d.good d.z :=
  fun _ h px => False.elim (r.nonzero (r.trans px h))

theorem atOne : d.rangeAt d.o ∧ d.exactAt d.o := by
  constructor
  · intro e h
    rw [r.logOne] at h
    exact ⟨d.o,r.refl _,.inl rfl,r.logOne.trans (r.anti h (r.bottom _)).symm⟩
  · intro _ u p _ m
    rw [r.unique m (r.unit u),r.logOne,r.addZero]

theorem goodNext {a : U} (h : d.good a) : d.good (d.s a) := by
  intro x hx px
  rcases r.belowS hx with b|b
  · exact h x b px
  subst x
  rcases r.zero a with t|pa
  · rw [t,r.so]; exact r.atOne
  constructor
  · intro e he
    rcases r.belowS (r.trans he (r.nextLog a)) with b|b
    · obtain ⟨y,l,j,eq⟩ := (h a (r.refl _) pa).1 e b
      exact ⟨y,r.trans l (r.up _),j,eq⟩
    have ei : d.L (d.s a) = e := r.anti (by rw [b]; exact r.nextLog a) he
    refine ⟨d.s a,r.refl _,.inr ⟨r.addMono pa (r.refl _),?_⟩,ei⟩
    rw [r.predS,ei,b]
    exact r.strict _
  · intro j u p pu m
    obtain ⟨q,hq,pq,eq,jq⟩ := r.jumpHalf pa j
    have sm : d.le q (d.s a) := r.trans hq (r.up _)
    obtain ⟨v,_,mv⟩ := r.lower m sm
    have b := (h q hq pq).2 jq u v pu mv
    rw [eq] at m ⊢
    rw [r.unique m (r.distr mv mv)]
    change d.L (d.twice v) = _
    rw [(r.binary (r.positive mv pq pu)).1,b,(r.binary pq).1]
    unfold Data.s
    rw [r.addAssoc,r.addAssoc,r.addComm d.o (d.L u)]

theorem additive : d.Additive d.start := by
  constructor
  · intro x y hx hy
    exact ⟨r.goodDown _ _ hx.1 hy,fun u hu =>
      r.goodDown _ _ (hx.2 u hu) (r.addMono hy (r.refl u))⟩
  · have h := r.goodNext r.goodZero
    rw [r.so] at h
    refine ⟨h,?_⟩
    intro u hu
    rw [r.addComm]
    exact r.goodNext hu
  · intro x y hx hy
    refine ⟨hx.2 _ hy.1,?_⟩
    intro u hu
    rw [r.addAssoc]
    exact hx.2 _ (hy.2 _ hu)

theorem closed {P : SetP U} (a : d.Additive P) : d.Closed (d.core P) := by
  constructor
  · constructor
    · intro x y hx hy
      refine ⟨a.down _ _ hx.1 hy,?_⟩
      intro u hu
      obtain ⟨p,hp,m⟩ := hx.2 u hu
      obtain ⟨q,l,n⟩ := r.lower m hy
      exact ⟨q,a.down _ _ hp l,n⟩
    · exact ⟨a.one,fun u hu => ⟨u,hu,r.unit _⟩⟩
    · intro x y hx hy
      refine ⟨a.add hx.1 hy.1,?_⟩
      intro u hu
      obtain ⟨p,hp,m⟩ := hx.2 u hu
      obtain ⟨q,hq,n⟩ := hy.2 u hu
      exact ⟨_,a.add hp hq,r.distr m n⟩
  · intro x y hx hy
    obtain ⟨p,hp,m⟩ := hx.2 y hy.1
    refine ⟨p,⟨hp,?_⟩,m⟩
    intro u hu
    obtain ⟨v,hv,n⟩ := hy.2 u hu
    obtain ⟨w,hw,s⟩ := hx.2 v hv
    exact ⟨w,hw,r.assoc m n s⟩

end Data.Rules
end Elementary

namespace Elementary.Data
open Thinning
variable {U : Type} (d : Data U)

-- Positive inputs avoid the extra zero convention L(0) = 0.
def scale (P : SetP U) (e : U) := ∃ x, P x ∧ d.pos x ∧ d.L x = e
def pull (P Q : SetP U) (x : U) := P x ∧ Q (d.L x)

def cut (A : SetP U) : Nat → SetP U
  | 0 => d.core A
  | j+1 => d.pull (d.core A) (cut (d.scale (d.core A)) j)

-- Inputs to a recursive step. The selected region supplies all
-- smaller heights and exact products at jump points.
structure Region (A : SetP U) extends d.Additive A : Prop where
  good : ∀ {x}, A x → d.good x

structure Result (A : SetP U) (j : Nat) : Prop where
  subset : ∀ {x}, d.cut A j x → d.core A x
  closed : d.Closed (d.cut A j)
  total : Within (d.cut A j) (d.graph j)
  preserves : Preserves (d.cut A j) (d.graph j)

end Elementary.Data

namespace Elementary.Data.Rules
open Thinning
variable {U : Type} {d : Data U} {P Q A : SetP U} (r : d.Rules)
include r

theorem startRegion : d.Region d.start :=
  ⟨r.additive,fun hx => hx.1⟩

theorem restrict (a : d.Region A) : d.Region (d.core A) :=
  ⟨(r.closed a.toAdditive).toAdditive,fun hx => a.good hx.1⟩

theorem twicePos {x : U} (p : d.pos x) : d.pos (d.twice x) :=
  r.trans (r.posS d.o) (r.addMono p p)

theorem comparable {x z : U} (pz : d.pos z) (e : d.L z = d.L x) :
    d.le x (d.twice z) := by
  apply Classical.byContradiction
  intro h
  have m := r.logMono (r.below h)
  rw [(r.binary pz).1,e] at m
  exact r.strict _ m

-- This estimate is a consequence of the binary rules on the region.
-- It is not assumed on the ambient structure.
theorem product {x u p : U} (hx : d.good x) (px : d.pos x) (pu : d.pos u)
    (m : d.M x u p) :
    d.le (d.add (d.L x) (d.L u)) (d.L p) ∧
    d.le (d.L p) (d.s (d.add (d.L x) (d.L u))) := by
  obtain ⟨z,l,j,e⟩ := (hx x (r.refl _) px).1 _ (r.refl _)
  obtain ⟨v,b,n⟩ := r.lower m l
  have pz := r.jumpPos j
  have eqn := (hx z l pz).2 j u v pu n
  rw [e] at eqn
  obtain ⟨w,bw,mw⟩ := r.lower (r.distr n n) (r.comparable pz e)
  rw [r.unique mw m] at bw
  have h : d.le (d.L p) (d.L (d.twice v)) := r.logMono bw
  rw [(r.binary (r.positive n pz pu)).1,eqn] at h
  exact ⟨eqn ▸ r.logMono b,h⟩

theorem scaleDown (a : d.Region P) : Down d.le (d.scale P) := by
  rintro e f ⟨x,hx,px,eq⟩ hf
  subst e
  obtain ⟨y,b,j,t⟩ := (a.good hx x (r.refl _) px).1 f hf
  exact ⟨y,a.down _ _ hx b,r.jumpPos j,t⟩

theorem scaleRegion (a : d.Region P) (c : d.Closed P) : d.Region (d.scale P) := by
  constructor
  · refine ⟨r.scaleDown a,?_,?_⟩
    · refine ⟨d.twice d.o,a.add a.one a.one,r.twicePos r.onePos,?_⟩
      rw [(r.binary r.onePos).1,r.logOne,r.so]
    · rintro e f ⟨x,hx,px,rfl⟩ ⟨y,hy,py,rfl⟩
      obtain ⟨p,hp,m⟩ := c.prod hx hy
      exact r.scaleDown a _ _ ⟨p,hp,r.positive m px py,rfl⟩
        (r.product (a.good hx) px py m).1
  · rintro e ⟨x,hx,_,rfl⟩
    exact r.goodDown _ _ (a.good hx) (r.logSmall _)

theorem addLog (b : d.Additive Q) {x y : U} (hx : Q (d.L x)) (hy : Q (d.L y)) :
    Q (d.L (d.add x y)) := by
  suffices ∀ u v, d.le u v → Q (d.L v) → Q (d.L (d.add u v)) by
    rcases r.linear x y with l|l
    · exact this x y l hy
    rw [r.addComm]
    exact this y x l hx
  intro u v l h
  rcases r.zero v with e|p
  · subst v
    rw [r.addComm,r.addZero,r.anti l (r.bottom _)]
    exact h
  have z : d.le (d.L (d.add u v)) (d.L (d.twice v)) :=
    r.logMono (r.addMono l (r.refl _))
  rw [(r.binary p).1] at z
  exact b.down _ _ (b.add h b.one) z

theorem prodLog (b : d.Additive Q) {x y p : U} (a : d.good x)
    (hx : Q (d.L x)) (hy : Q (d.L y)) (m : d.M x y p) : Q (d.L p) := by
  have z : ∀ u v, u = d.z → d.M u v p → Q (d.L v) → Q (d.L p) := by
    intro u v eqn n q
    obtain ⟨w,h,l⟩ := r.lower (r.unit v) (show d.le u d.o by rw [eqn]; exact r.bottom _)
    rw [r.unique l n] at h
    exact b.down _ _ q (r.logMono h)
  rcases r.zero x with e|px
  · exact z _ _ e m hy
  rcases r.zero y with e|py
  · exact z _ _ e (r.comm m) hx
  exact b.down _ _ (b.add (b.add hx hy) b.one) (r.product a px py m).2

theorem pulled (a : d.Region P) (c : d.Closed P) (b : d.Additive Q) :
    d.Closed (d.pull P Q) := by
  constructor
  · constructor
    · exact fun x y hx hy => ⟨a.down x y hx.1 hy,b.down _ _ hx.2 (r.logMono hy)⟩
    · exact ⟨a.one,b.down _ _ b.one (r.logSmall _)⟩
    · exact fun hx hy => ⟨a.add hx.1 hy.1,r.addLog b hx.2 hy.2⟩
  · intro x y hx hy
    obtain ⟨p,hp,m⟩ := c.prod hx.1 hy.1
    exact ⟨p,⟨hp,r.prodLog b (a.good hx.1) hx.2 hy.2 m⟩,m⟩

-- The exponent itself is obtained at the lower level. Its
-- membership in the image supplies a positive upper witness.
theorem lift (a : d.Region P) (b : d.Additive Q)
    (sub : ∀ {e}, Q e → d.scale P e) {j : Nat} (t : Within Q (d.graph j)) :
    Within (d.pull P Q) (d.graph (j+1)) := by
  intro x hx
  have h := b.down _ _ (b.add hx.2 b.one) (r.nextLog x)
  obtain ⟨e,he,g⟩ := t (d.twice (d.L (d.s x))) (b.add h h)
  obtain ⟨w,hw,pw,eqn⟩ := sub he
  obtain ⟨y,hy,jy,ey⟩ := (a.good hw w (r.refl _) pw).1 e
    (by rw [eqn]; exact r.refl _)
  exact ⟨y,⟨a.down _ _ hw hy,ey.symm ▸ he⟩,jy,ey.symm ▸ g⟩

theorem preserve {j : Nat} (t : Within P (d.graph j)) : Preserves P (d.graph j) := by
  intro x y hx g
  obtain ⟨z,hz,b⟩ := t x hx
  exact r.functional j b g ▸ hz

theorem levels (a : d.Region A) (j : Nat) : d.Result A j := by
  induction j generalizing A with
  | zero =>
    have c := r.closed a.toAdditive
    have t : Within (d.cut A 0) (d.graph 0) := fun _ hx => c.prod hx hx
    exact ⟨fun hx => hx,c,t,r.preserve t⟩
  | succ j ih =>
    have b := r.restrict a
    have c := r.closed a.toAdditive
    have u := ih (r.scaleRegion b c)
    have t := r.lift b u.closed.toAdditive (fun he => (u.subset he).1) u.total
    exact ⟨fun hx => hx.1,r.pulled b c u.closed.toAdditive,t,r.preserve t⟩

theorem elementary (j : Nat) : d.Result d.start j := r.levels r.startRegion j

end Elementary.Data.Rules
