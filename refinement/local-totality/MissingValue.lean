/-
No downward closed set containing 2 can support local totality of
the displayed graph if a single carefully chosen logarithm value
is missing. The perturbed function is monotone and unbounded.
-/
import OldLanguage
set_option autoImplicit false

namespace MissingValue
open Thinning Standard Quotients

def log (r n : Nat) := if n.log2 = r then r - 1 else n.log2

theorem normal {r n : Nat} (lt : n < 2^r) (hr : 1 ≤ r) :
    log r n = n.log2 := by
  have h : n.log2 < r := by
    by_cases e : n = 0
    · subst n; have := Nat.log2_le_self 0; omega
    exact (Nat.log2_lt e).2 lt
  exact if_neg (Nat.ne_of_lt h)

theorem missing (r : Nat) (hr : 1 ≤ r) (n : Nat) : log r n ≠ r := by
  unfold log
  split <;> omega

theorem close (r n : Nat) : log r n ≤ n.log2 ∧ n.log2 ≤ log r n + 1 := by
  unfold log
  split <;> omega

theorem mono (r : Nat) {n m : Nat} (h : n ≤ m) : log r n ≤ log r m := by
  have hnm : n.log2 ≤ m.log2 := by
    by_cases hn : n = 0
    · subst n; have := Nat.log2_le_self 0; omega
    exact (Nat.le_log2 (n:=m) (by omega)).mpr
      (Nat.le_trans (Nat.log2_self_le hn) h)
  unfold log
  split <;> split <;> omega

theorem unbounded (r u : Nat) : ∃ t, u < log r t := by
  have p := close r (2^(u+2))
  rw [Nat.log2_two_pow] at p
  exact ⟨2^(u+2),by omega⟩

theorem above {L : Nat → Nat} (ord : ∀ a b, a ≤ b → L a ≤ L b)
    (pos : ∀ x, 2 ≤ x → 1 ≤ L (x+1))
    (k x y : Nat) (hx : 2 ≤ x) (g : graph L k x y) : x < y := by
  induction k generalizing x y with
  | zero =>
    rw [graph,mult_iff] at g
    exact g.symm ▸ sqStrict hx
  | succ k ih =>
    have b := pos x hx
    have c := ih _ _ (by omega : 2 ≤ 2 * L (x+1)) g.2
    apply Nat.lt_of_not_le
    intro e
    have := ord y (x+1) (by omega)
    omega

def Rising (L : Nat → Nat) (y : Nat) :=
  y = 1 ∨ (2 ≤ y ∧ L (y-1) < L y)

theorem risingOrdered {r y z : Nat} (hz : Rising (log r) z) (hy : 1 ≤ y) (h : y < z) :
    log r y < log r z := by
  rcases hz with e|⟨_,f⟩
  · omega
  exact Nat.lt_of_le_of_lt (mono r (show y ≤ z-1 by omega)) f

theorem unique (r k x y z : Nat)
    (p : graph (log r) k x y) (q : graph (log r) k x z) : y = z := by
  induction k generalizing x y z with
  | zero => exact uniqueGraph 0 x y z p q
  | succ k ih =>
    rw [graph] at p q
    have e := ih _ _ _ p.2 q.2
    rcases Nat.lt_trichotomy y z with h|h|h
    · have := risingOrdered (r:=r) q.1 (show 1 ≤ y by rcases p.1 with a|a <;> omega) h
      omega
    · exact h
    · have := risingOrdered (r:=r) p.1 (show 1 ≤ z by rcases q.1 with a|a <;> omega) h
      omega

-- A standard output below the altered interval is still an output.
theorem retained {r : Nat} (hr : 2 ≤ r) (k x : Nat) (small : growth k x < 2^r) :
    graph (log r) k x (growth k x) := by
  induction k generalizing x with
  | zero => exact (mult_iff _ _ _).mpr rfl
  | succ k ih =>
    have a := squareLower (k+1) x
    have b := Nat.lt_two_pow_self (n:=r)
    have low : x+1 < 2^r := by
      by_cases h : 2 ≤ x
      · have := sqStrict h; omega
      omega
    have e := (graph_iff (k+1) x _).mpr rfl
    rw [graph] at e ⊢
    rw [normal small (by omega), normal (show growth (k+1) x - 1 < 2^r by omega) (by omega),
      normal low (by omega)]
    refine ⟨e.1,?_⟩
    rw [growth,Nat.log2_two_pow]
    apply ih
    rw [growth] at small
    exact Nat.lt_trans Nat.lt_two_pow_self small

def gap (k c : Nat) := growth k (2*c)

theorem gapLarge (k c : Nat) (hc : 2 ≤ c) : c < gap k c := by
  have := squareLower k (2*c)
  have := sqStrict (a:=2*c) (by omega)
  unfold gap; omega

theorem noOutput (k c : Nat) (hc : 2 ≤ c) (y : Nat) :
    ¬graph (log (gap k c)) (k+1) (2^c-1) y := by
  intro g
  have h := gapLarge k c hc
  have e : log (gap k c) (2^c-1+1) = c := by
    rw [Nat.sub_add_cancel (Nat.pow_pos (by decide)),log,Nat.log2_two_pow,if_neg (by omega)]
  rw [graph,e] at g
  have present := retained (r:=gap k c) (by omega) k (2*c) Nat.lt_two_pow_self
  exact missing _ (by omega) y (unique _ _ _ _ _ g.2 present)

theorem noCut {G : Rel Nat} (larger : ∀ x y, 2 ≤ x → G x y → x < y)
    (z : Nat) (absent : ∀ y, ¬G z y) (P : SetP Nat) (base : P 2)
    (d : Down (· ≤ ·) P) (t : Within P G) : False := by
  have all : ∀ n : Nat, P (2+n) := by
    intro n
    induction n with
    | zero => exact base
    | succ n ih =>
      obtain ⟨y,hy,g⟩ := t _ ih
      have := larger _ _ (by omega) g
      exact d y _ hy (by omega)
  obtain ⟨y,_,g⟩ := t z (d _ _ (all z) (Nat.le_add_left _ _))
  exact absent y g

theorem obstruction (k c : Nat) (hc : 2 ≤ c) (P : SetP Nat)
    (base : P 2) (d : Down (· ≤ ·) P)
    (t : Within P (graph (log (gap k c)) (k+1))) : False := by
  have h := gapLarge k c hc
  apply noCut _ _ (noOutput k c hc) P base d t
  apply above (fun _ _ => mono _) _
  intro x hx
  have a : 1 ≤ (x+1).log2 := (Nat.le_log2 (by omega)).2 (by show 2 ≤ x+1; omega)
  unfold log; split <;> omega

-- Transport of the old length term to the LFCS language.
def width (r n : Nat) := if n = 0 then 0 else log r n + 1

theorem width_value {r a : Nat} (h : a ≠ r+1) : ∃ t, width r t = a := by
  by_cases z : a = 0
  · exact ⟨0,by simp [width,z]⟩
  have pos := Nat.pow_pos (n:=a-1) (by decide : 0 < 2)
  refine ⟨2^(a-1),?_⟩
  rw [width,if_neg (Nat.ne_of_gt pos),log,Nat.log2_two_pow,if_neg (by omega)]
  omega

theorem first_all (x : Nat) : nextCut (initial (· - ·)) (exactTest id) x := by
  have h := initial_all (add := (· + ·)) Nat.add_sub_cancel
  apply (next_iff 2 (exactTest id) h x).mpr
  refine ⟨trivial,?_⟩
  intro u _
  by_cases z : u = 0
  · exact ⟨x,trivial,by simp [exactTest,id,divide,z]⟩
  exact ⟨x*u,trivial,by simp [exactTest,id,divide,z,Nat.mul_div_cancel _ (by omega : 0 < u)]⟩

-- Any range containing one of v, v+1 for every v suffices.
theorem quotient {V : Nat → Nat} (dense : ∀ v, ∃ t, V t = v ∨ V t = v+1)
    (x u : Nat) : ∃ z, exactTest V x u z := by
  by_cases a : V u = 0
  · exact ⟨x,by simp [exactTest,divide,a]⟩
  by_cases b : V u = 1
  · exact ⟨x,by simp [exactTest,divide,b]⟩
  have pos : 0 < V u := by omega
  obtain ⟨z,hz⟩ := dense (V x * V u)
  refine ⟨z,?_⟩
  rw [exactTest,divide,if_neg a]
  apply Nat.le_antisymm
  · exact (Nat.le_div_iff_mul_le pos).mpr (by omega)
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul pos,Nat.succ_mul]
    omega

-- Even the exact membership test can hold everywhere while there
-- is no smaller cut with local totality for the chosen growth graph.
theorem second_all (r x : Nat) :
    second (· - ·) (exactTest id) (exactTest (width r)) x := by
  refine ⟨first_all x,?_⟩
  intro u
  have h : ∀ v, ∃ t, width r t = v ∨ width r t = v+1 := by
    intro v
    by_cases e : v = r+1
    · obtain ⟨t,ht⟩ := width_value (r:=r) (a:=v+1) (by omega)
      exact ⟨t,.inr ht⟩
    obtain ⟨t,ht⟩ := width_value e
    exact ⟨t,.inl ht⟩
  obtain ⟨z,hz⟩ := quotient h x u
  exact ⟨z,fun _ => ⟨first_all z,hz⟩⟩
end MissingValue
