/-
Changing the graph can change the answer even in the absence of
global order laws. Use only the bounded packet at 2, inequalities
for 0 and 1, and first-order logic. See representations.txt.
-/
import Thinning
set_option autoImplicit false

namespace Capped
open Thinning

structure Data (U : Type) where
  le : Rel U
  two : U
  next : U → U
  add : U → U → U
  pad : U → U
  B : Nat → U → U → U → Prop
  S : Nat → Rel U
  G : Rel U
  j : Nat
  n : Nat

namespace Data
variable {U : Type} (d : Data U)

-- Restrict both endpoints of a relation. For a fixed n the chain
-- implication in Packet is a bounded formula after unrolling.
def onSet (P : SetP U) (R : Rel U) : Rel U := fun a b => P a ∧ P b ∧ R a b

structure Packet (w : U) : Prop where
  refl : d.le w w
  trans : ∀ x, d.le x w → ∀ y, d.le y x → d.le y w
  linear : ∀ x y, d.le x w → d.le y w → d.le x y ∨ d.le y x
  anti : ∀ x, d.le x w → d.le w x → x = w
  base : d.le d.two w ∨ d.le w d.two
  up : d.le w (d.next w)
  discrete : ∀ x, d.le x w → x ≠ w → d.le (d.next x) w
  twice : d.add d.two w = d.next (d.next w)
  mono : ∀ x y u, d.le x w → d.le y w → d.le u w →
    d.le y x → d.le (d.add y u) (d.add x u)
  padOr : d.pad w = w ∨ d.pad w = d.two
  duplicate : ∀ x u, d.le x w → d.le u w →
    d.add (d.add x x) u = d.add x (d.add x u)
  start : d.B 0 d.two w (d.add (d.pad w) (d.pad w))
  weaken : ∀ i, i ≤ d.j → ∀ x y u z, d.le x w → d.le y w → d.le u w →
    d.le z w → d.le y x → d.B i x u z → d.B i y u z
  trim : ∀ i, i ≤ d.j → ∀ x t, d.le x w → d.le t w → d.B i x x t →
    ∃ y, d.le y t ∧ d.S i x y
  comp : ∀ i, i ≤ d.j → ∀ x t u v r, d.le x w → d.le t w → d.le u w →
    d.le v w → d.le r w → d.S i x t → d.B i x u v → d.B i x v r → d.B i t u r
  lift : ∀ i, i < d.j → ∀ x v r, d.le x w → d.le v w → d.le r w →
    d.S i x v → d.S i v r → d.B (i+1) d.two x r
  fit : ∀ x t, d.le x w → d.le t w →
    Chain (onSet (fun u => d.le u w) (d.S d.j)) d.n x t →
    ∃ y, d.le y t ∧ d.G x y
  grow : ∀ x y, d.le x w → d.le y w → d.G x y → d.le x y
  growth : ∀ x y, d.le x w → d.le y w → d.le d.two x → d.G x y → x ≠ y
  unique : ∀ x y z, d.le x w → d.le y w → d.le z w → d.G x y → d.G x z → y = z

def safe (w : U) := d.Packet w ∧ ∀ u, d.le u w → d.Packet u
def center (x : U) := d.safe x ∧ ∀ u, d.safe u → d.le x u ∨ d.le u x
def last (y : U) := d.safe y ∧ ¬d.safe (d.next y)
def graph (x y : U) := d.safe y ∧ d.le x y ∧
  (d.G x y ∨ (d.last y ∧ ∀ z, d.le z y → ¬d.G x z))

theorem safeDown : Down d.le d.safe := by
  intro x y hx hy
  exact ⟨hx.2 y hy,fun z hz => hx.2 z (hx.1.trans y hy z hz)⟩

theorem centerDown : Down d.le d.center := by
  intro x y hx hy
  refine ⟨d.safeDown x y hx.1 hy,?_⟩
  intro u hu
  rcases hx.2 u hu with a|b
  · exact .inl (hu.1.trans x a y hy)
  exact hx.1.1.linear y u hy b

theorem noLarger {v : U} (hv : d.last v) (z : U) (hz : d.safe z)
    (le : d.le v z) : v = z := by
  by_cases e : v = z
  · exact e
  exact False.elim (hv.2 (d.safeDown _ _ hz (hz.1.discrete v le e)))

theorem centerNext (h : ¬∃ v, d.center v ∧ d.last v)
    (x : U) (hx : d.center x) : d.center (d.next x) := by
  classical
  have a : d.safe (d.next x) := Classical.byContradiction fun t => h ⟨x,hx,hx.1,t⟩
  refine ⟨a,?_⟩
  intro u hu
  rcases hx.2 u hu with b|c
  · by_cases e : x = u
    · rw [← e]; exact .inr hx.1.1.up
    exact .inl (hu.1.discrete x b e)
  exact .inr (a.1.trans x hx.1.1.up u c)

theorem centerBase (h : d.safe d.two) : d.center d.two :=
  ⟨h,fun _ hu => hu.1.base⟩

theorem cover {a b : U} (ha : d.center a) (hb : d.center b) :
    ∃ w, d.center w ∧ d.le a w ∧ d.le b w := by
  rcases ha.2 b hb.1 with h|h
  · exact ⟨b,hb,h,hb.1.1.refl⟩
  exact ⟨a,ha,ha.1.1.refl,h⟩

theorem cover3 {a b c : U} (ha : d.center a) (hb : d.center b) (hc : d.center c) :
    ∃ w, d.center w ∧ d.le a w ∧ d.le b w ∧ d.le c w := by
  obtain ⟨x,hx,p,q⟩ := d.cover ha hb
  obtain ⟨w,hw,u,v⟩ := d.cover hx hc
  exact ⟨w,hw,hw.1.1.trans _ u _ p,hw.1.1.trans _ u _ q,v⟩

theorem cover5 {a b c e f : U} (ha : d.center a) (hb : d.center b) (hc : d.center c)
    (he : d.center e) (hf : d.center f) :
    ∃ w, d.center w ∧ d.le a w ∧ d.le b w ∧ d.le c w ∧ d.le e w ∧ d.le f w := by
  obtain ⟨x,hx,p,q,r⟩ := d.cover3 ha hb hc
  obtain ⟨w,hw,u,v,t⟩ := d.cover3 hx he hf
  exact ⟨w,hw,hw.1.1.trans _ u _ p,hw.1.1.trans _ u _ q,
    hw.1.1.trans _ u _ r,v,t⟩

-- If one output is central then every other output equals it.
theorem comparable {x y z : U} (h : d.graph x y) (g : d.graph x z)
    (le : d.le y z) : y = z := by
  rcases h.2.2 with a|b
  · rcases g.2.2 with c|e
    · exact g.1.1.unique _ _ _ g.2.1 le g.1.1.refl a c
    exact False.elim (e.2 y le a)
  exact d.noLarger b.1 z g.1 le

theorem terminal {v : U} (hv : d.center v) (endv : d.last v) :
    Within d.center d.graph := by
  intro x hx
  have bound : d.le x v := by
    rcases hx.2 v hv.1 with t|t
    · exact t
    rw [← d.noLarger endv _ hx.1 t]; exact hv.1.1.refl
  by_cases h : ∃ y, d.le y v ∧ d.G x y
  · obtain ⟨y,le,g⟩ := h
    have c := d.centerDown _ _ hv le
    exact ⟨y,c,c.1,hv.1.1.grow _ _ bound le g,.inl g⟩
  exact ⟨v,hv,hv.1,bound,.inr ⟨endv,fun z l r => h ⟨z,l,r⟩⟩⟩

end Data
end Capped

namespace Capped.Data
open Thinning
variable {U : Type} (d : Data U)

def region (x : U) := d.center x ∧ ∀ u, d.center u → d.center (d.add x u)
def bound (i : Nat) (x u z : U) :=
  d.center x ∧ d.center u ∧ d.center z ∧ d.B i x u z
def sq (i : Nat) := onSet d.center (d.S i)

theorem seed (h : d.safe d.two) (openEnd : ¬∃ y, d.center y ∧ d.last y) :
    Seed d.le d.two d.region (d.bound 0) := by
  have two := d.centerBase h
  have base : d.region d.two := by
    refine ⟨two,?_⟩
    intro u hu
    rw [hu.1.1.twice]
    exact d.centerNext openEnd _ (d.centerNext openEnd u hu)
  refine ⟨?_,base,?_⟩
  · intro x y hx hy
    have a := d.centerDown x y hx.1 hy
    refine ⟨a,?_⟩
    intro u hu
    obtain ⟨w,hw,l,m,n⟩ := d.cover3 hx.1 a hu
    exact d.centerDown _ _ (hx.2 u hu) (hw.1.1.mono _ _ _ l m n hy)
  · intro u hu
    have p : d.region (d.pad u) := by
      rcases hu.1.1.1.padOr with l|r
      · rw [l]; exact hu
      rw [r]; exact base
    have q := p.2 _ p.1
    refine ⟨_,⟨q,?_⟩,two,hu.1,q,hu.1.1.1.start⟩
    intro v hv
    obtain ⟨_,hw,a,b⟩ := d.cover p.1 hv
    rw [hw.1.1.duplicate _ _ a b]
    exact p.2 _ (p.2 _ hv)

theorem ladder (two : d.center d.two) : Ladder d.j d.le d.two d.bound d.sq := by
  constructor
  · intro i hi
    constructor
    · rintro x y u z le ⟨a,b,c,g⟩
      have v := d.centerDown _ _ a le
      obtain ⟨_,hw,l,m,n,p,_⟩ := d.cover5 a v b c a
      exact ⟨v,b,c,hw.1.1.weaken i hi _ _ _ _ l m n p le g⟩
    · rintro x t ⟨a,_,c,g⟩
      obtain ⟨_,hw,l,m⟩ := d.cover a c
      obtain ⟨y,n,b⟩ := hw.1.1.trim i hi _ _ l m g
      exact ⟨y,n,a,d.centerDown _ _ c n,b⟩
    · rintro x t u v r ⟨a,b,e⟩ ⟨_,c,f,g⟩ ⟨_,_,k,z⟩
      obtain ⟨_,hw,l,m,n,p,q⟩ := d.cover5 a b c f k
      exact ⟨b,c,k,hw.1.1.comp i hi _ _ _ _ _ l m n p q e g z⟩
  · rintro i hi x v r ⟨a,b,e⟩ ⟨_,c,g⟩
    obtain ⟨_,hw,l,m,n⟩ := d.cover3 a b c
    exact ⟨two,a,c,hw.1.1.lift i hi _ _ _ l m n e g⟩

theorem enlarge {S : Rel U} {w r : U} (h : d.safe r) (l : d.le w r)
    (m : Nat) (x y : U) (c : Chain (onSet (fun u => d.le u w) S) m x y) :
    Chain (onSet (fun u => d.le u r) S) m x y := by
  induction m generalizing x with
  | zero => exact c
  | succ m ih =>
    obtain ⟨v,⟨a,b,g⟩,t⟩ := c
    exact ⟨v,⟨h.1.trans _ l _ a,h.1.trans _ l _ b,g⟩,ih v t⟩

theorem enclose (i m : Nat) (x t : U) (h : d.center x)
    (c : Chain (d.sq i) m x t) :
    ∃ w, d.center w ∧ d.le x w ∧ d.le t w ∧
      Chain (onSet (fun u => d.le u w) (d.S i)) m x t := by
  induction m generalizing x with
  | zero =>
    change x = t at c
    subst t
    exact ⟨x,h,h.1.1.refl,h.1.1.refl,rfl⟩
  | succ m ih =>
    obtain ⟨v,⟨_,b,g⟩,s⟩ := c
    obtain ⟨w,hw,r,q,u⟩ := ih v b s
    obtain ⟨z,hz,f,l⟩ := d.cover h hw
    exact ⟨z,hz,f,hz.1.1.trans _ l _ q,v,⟨f,hz.1.1.trans _ l _ r,g⟩,
      d.enlarge hz.1 l m _ _ u⟩

def thin := Cut d.region d.bound d.j

theorem included (x : U) (a : d.thin x) : d.center x := by
  have sub : ∀ i, Cut d.region d.bound i x → d.center x := by
    intro i
    induction i with
    | zero => exact fun z => z.1.1
    | succ i ih => exact fun z => ih z.1
  exact sub d.j a

theorem unbounded (h : d.safe d.two) (openEnd : ¬∃ y, d.center y ∧ d.last y) :
    Down d.le d.thin ∧ d.thin d.two ∧ Within d.thin d.graph := by
  obtain ⟨a,b,r⟩ := climb (d.ladder (d.centerBase h)) (d.seed h openEnd) d.j (Nat.le_refl _)
  refine ⟨a,b,?_⟩
  intro x hx
  obtain ⟨t,ht,c⟩ := chainWithin r d.n x hx
  obtain ⟨w,hw,l,m,s⟩ := d.enclose _ _ _ _ (d.included x hx) c
  obtain ⟨y,ly,g⟩ := hw.1.1.fit _ _ l m s
  have py := a t y ht ly
  exact ⟨y,py,(d.included y py).1,hw.1.1.grow _ _ l (hw.1.1.trans _ m _ ly) g,
    Or.inl g⟩

-- The predicate is explicit, including the case split.
def domain (x : U) :=
  ((∃ y, d.center y ∧ d.last y) ∧ d.center x) ∨
  ((¬∃ y, d.center y ∧ d.last y) ∧ d.thin x)

theorem localTotal (h : d.safe d.two) :
    Down d.le d.domain ∧ d.domain d.two ∧ Within d.domain d.graph ∧
    Preserves d.domain d.graph ∧
    ∀ x y z, d.domain x → d.graph x y → d.graph x z → y = z := by
  have sub : ∀ x, d.domain x → d.center x := by
    rintro x (⟨_,b⟩|⟨_,b⟩)
    · exact b
    exact d.included x b
  have r : Down d.le d.domain ∧ d.domain d.two ∧ Within d.domain d.graph := by
    by_cases e : ∃ y, d.center y ∧ d.last y
    · have eq : d.domain = d.center := by funext x; simp [domain,e]
      rw [eq]
      obtain ⟨v,hv,b⟩ := e
      exact ⟨d.centerDown,d.centerBase h,d.terminal hv b⟩
    have eq : d.domain = d.thin := by funext x; simp [domain,e]
    rw [eq]
    exact d.unbounded h e
  have same : ∀ x y z, d.domain y → d.graph x y → d.graph x z → y = z := by
    intro x y z py u v
    rcases (sub y py).2 z v.1 with s|s
    · exact d.comparable u v s
    exact (d.comparable v u s).symm
  refine ⟨r.1,r.2.1,r.2.2,?_,?_⟩
  · intro x y hx g
    obtain ⟨t,pt,b⟩ := r.2.2 x hx
    exact same x t y pt b g ▸ pt
  · intro x y z hx u v
    obtain ⟨t,pt,b⟩ := r.2.2 x hx
    exact (same _ _ _ pt b u).symm.trans (same _ _ _ pt b v)

end Capped.Data

namespace Capped
open Thinning Standard

theorem forget {U : Type} {P : SetP U} {R : Rel U} (n : Nat) (x t : U)
    (a : Chain (Data.onSet P R) n x t) : Chain R n x t := by
  induction n generalizing x with
  | zero => exact a
  | succ n ih =>
    obtain ⟨v,⟨_,_,e⟩,h⟩ := a
    exact ⟨v,e,ih v h⟩

noncomputable def arithmetic (k : Nat) : Data Nat :=
  ⟨(· ≤ ·),2,Nat.succ,Nat.add,max 2,budget,square,Standard.graph Nat.log2 k,k,2*k+2⟩

theorem lower (k x y : Nat) (g : Standard.graph Nat.log2 k x y) : x ≤ y := by
  have h := squareLower k x
  rw [← (graph_iff _ _ _).mp g] at h
  by_cases z : x = 0
  · omega
  exact Nat.le_trans (Nat.le_mul_of_pos_right _ (by omega)) h

theorem truePacket (k w : Nat) : (arithmetic k).Packet w := by
  constructor
  · exact Nat.le_refl _
  · exact fun _ r _ l => Nat.le_trans l r
  · exact fun _ _ _ _ => Nat.le_total _ _
  · exact fun _ => Nat.le_antisymm
  · exact Nat.le_total _ _
  · exact Nat.le_succ _
  · exact fun _ h j => Nat.lt_of_le_of_ne h j
  · change 2 + w = w+1+1; omega
  · exact fun _ _ _ _ _ _ l => Nat.add_le_add_right l _
  · change max 2 w = w ∨ max 2 w = 2; omega
  · exact fun _ _ _ _ => Nat.add_assoc _ _ _
  · change budget 0 2 w (max 2 w + max 2 w)
    rw [← Nat.two_mul]
    exact start w
  · exact fun i _ x y u z _ _ _ _ => (rawLaws i).weaken x y u z
  · exact fun i _ x t _ _ => (rawLaws i).trim x t
  · exact fun i _ x t u v r _ _ _ _ _ => (rawLaws i).compose x t u v r
  · exact fun i hi x v r _ _ _ => (Standard.ladder k).lift i hi x v r
  · exact fun x t _ _ h => fits k x t (forget _ _ _ h)
  · exact fun x y _ _ => lower k x y
  · intro x y _ _ h g
    change 2 ≤ x at h
    have l := Nat.lt_of_lt_of_le (sqStrict h) (squareLower k x)
    rw [← (graph_iff _ _ _).mp g] at l
    exact Nat.ne_of_lt l
  · exact fun x y z _ _ _ => uniqueGraph k x y z

theorem trueSafe (k w : Nat) : (arithmetic k).safe w :=
  ⟨truePacket k w,fun _ _ => truePacket k _⟩

theorem intended (k x y : Nat) :
    (arithmetic k).graph x y ↔ y = growth k x := by
  rw [← graph_iff]
  constructor
  · rintro ⟨_,_,g|⟨⟨_,t⟩,_⟩⟩
    · exact g
    exact False.elim (t (trueSafe _ _))
  exact fun g => ⟨trueSafe _ _,lower k x y g,.inl g⟩

end Capped

namespace Capped.Data
open Thinning

variable {U : Type} (d : Data U)

-- The extended domain meets the 2001 successor condition. If some
-- central element is last, every safe point is below it.
def interior (x : U) := d.safe x ∧ d.safe (d.next x)

def progress (x y : U) :=
  (d.interior x ∧ d.graph x y) ∨ (¬ d.interior x ∧ y = d.next x)

def extended (x : U) := (∃ y, d.center y ∧ d.last y) ∨ d.domain x

theorem belowLast {v x : U} (hv : d.center v) (t : d.last v) (h : d.safe x) :
    d.le x v := by
  rcases hv.2 x h with z|z
  · rw [← d.noLarger t x h z]; exact hv.1.1.refl
  exact z

theorem inside {x : U} (e : ¬∃ v, d.center v ∧ d.last v)
    (r : d.domain x) : d.interior x := by
  have t : d.center x := by
    rcases r with l|l
    · exact l.2
    exact d.included _ l.2
  exact ⟨t.1,(d.centerNext e _ t).1⟩

theorem extendedLocal (h : d.safe d.two) :
    Down d.le d.extended ∧ d.extended d.two ∧ Within d.extended d.progress ∧
    Preserves d.extended d.progress ∧
    (∀ x y z, d.extended x → d.progress x y → d.progress x z → y = z) := by
  obtain ⟨a,b,c,p,uniq⟩ := d.localTotal h
  refine ⟨?_,.inr b,?_,?_,?_⟩
  · rintro x y (l|r) u
    · exact .inl l
    exact .inr (a _ _ r u)
  · intro x hx
    by_cases e : ∃ y, d.center y ∧ d.last y
    · by_cases i : d.interior x
      · obtain ⟨v,hv,z⟩ := e
        have y := d.centerDown v x hv (d.belowLast hv z i.1)
        obtain ⟨t,_,g⟩ := d.terminal hv z x y
        exact ⟨t,.inl ⟨v,hv,z⟩,.inl ⟨i,g⟩⟩
      exact ⟨_,.inl e,.inr ⟨i,rfl⟩⟩
    have r := Or.resolve_left hx e
    obtain ⟨y,py,g⟩ := c x r
    exact ⟨y,.inr py,.inl ⟨d.inside e r,g⟩⟩
  · intro x y hx u
    by_cases e : ∃ y, d.center y ∧ d.last y
    · exact .inl e
    have r := Or.resolve_left hx e
    rcases u with ⟨_,g⟩|⟨u,_⟩
    · exact .inr (p _ _ r g)
    exact False.elim (u (d.inside e r))
  · rintro x y z hx (⟨i,g⟩|⟨i,rfl⟩) (⟨j,t⟩|⟨j,rfl⟩) <;> try contradiction
    · rcases hx with ⟨v,hv,s⟩|r
      · exact uniq _ _ _ (.inl ⟨⟨v,hv,s⟩,d.centerDown _ _ hv (d.belowLast hv s i.1)⟩) g t
      exact uniq _ _ _ r g t
    exact rfl

theorem interiorStep {x y : U} (i : d.interior x) (g : d.graph x y)
    (l : d.le d.two x) : x ≠ y := by
  rcases g.2.2 with u|u
  · exact g.1.1.growth _ _ g.2.1 g.1.1.refl l u
  intro eq
  subst y
  exact u.1.2 i.2

-- early is a true closed bounded calculation about 0,1 and 2.
theorem successor (h : d.safe d.two)
    (early : ∀ x, d.le x d.two → x ≠ d.two → d.le (d.next x) d.two)
    (x : U) (hx : d.extended x) : d.extended (d.next x) := by
  by_cases e : ∃ v, d.center v ∧ d.last v
  · exact .inl e
  obtain ⟨a,b,c,_⟩ := d.extendedLocal h
  have i := d.inside e (Or.resolve_left hx e)
  obtain ⟨y,r,g⟩ := c x hx
  rcases g with ⟨_,g⟩|⟨j,_⟩
  · by_cases l : d.le d.two x
    · exact a _ _ r (g.1.1.discrete _ g.2.1 (d.interiorStep i g l))
    have ne : x ≠ d.two := by
      intro eq
      exact l (eq.symm ▸ h.1.refl)
    exact a _ _ b (early x (i.1.1.base.resolve_left l) ne)
  exact False.elim (j i)

theorem strictLocal (up : ∀ x, d.le x (d.next x) ∧ x ≠ d.next x)
    (x y : U) (l : d.le d.two x) (g : d.progress x y) : d.le x y ∧ x ≠ y := by
  rcases g with ⟨i,t⟩|⟨_,rfl⟩
  · exact ⟨t.2.1,d.interiorStep i t l⟩
  exact up _

end Capped.Data

namespace Capped

theorem strictIntended (k x y : Nat) :
    (arithmetic k).progress x y ↔ y = Standard.growth k x := by
  have i : (arithmetic k).interior x := ⟨trueSafe _ _,trueSafe _ _⟩
  simp [Data.progress,i,intended]

end Capped
