/-
Numeral length, the substitution offset identity and the masks used
for counting byte positions in compact.txt. Positions of a mask
increase from the least significant bit. The input word itself is
stored most significant byte first.
-/
import Reported
import Xtab
import ProofCodes
set_option autoImplicit false
namespace Words
open CountLog Reported

-- A six-bit word starts with a symbol byte, whose top bit is set.
-- This lower bound alone is enough for all the witness bounds below.
def starts (p m : Nat) := 0 < m ∧ 2^(6*m-1) ≤ p

theorem lower {p m : Nat} (b : starts p m) : 6*m ≤ ProofCodes.len p := by
  obtain ⟨h,v⟩ := b
  have a := Nat.lt_of_lt_of_le (Nat.two_pow_pos _) v
  have := (Nat.le_log2 (Nat.ne_of_gt a)).mpr v
  unfold ProofCodes.len
  omega

-- The parameter 2^k has the term Double^k(1). Count ordinary
-- parentheses as well as the function symbol. Use the order
-- specified in compact.txt, with Double the last function.
def term : Nat → List Nat
  | 0 => [43]
  | k+1 => 38 :: 51 :: term k ++ [39]

theorem termLength (k : Nat) : (term k).length = 3*k+1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [term,ih]; omega

theorem explicitIndex {k p m : Nat} (b : starts p m) (seen : (term k).length ≤ m) :
    4 ≤ p ∧ 2^k ≤ p ∧ k < ProofCodes.len p := by
  have a := lower b
  rw [termLength] at seen
  exact ⟨Nat.le_trans (Nat.pow_le_pow_of_le (by decide : 1 < 2)
    (show 2 ≤ 6*m-1 by omega)) b.2,
    Nat.le_trans (Nat.pow_le_pow_of_le (by decide) (by omega)) b.2,by omega⟩

-- A step in a simultaneous substitution copies a chunk or replaces
-- a whole token. Allow different lengths of deleted variable names.
inductive Offset (d : Nat) : Nat → Nat → Nat → Nat → Prop where
  | nil : Offset d 0 0 0 0
  | copy {i j v b} (n : Nat) : Offset d i j v b → Offset d (i+n) (j+n) v b
  | put {i j v b} (n : Nat) : Offset d i j v b → Offset d (i+n) (j+d) (v+1) (b+n)

theorem offset {d i j v b : Nat} (h : Offset d i j v b) :
    i + v*d = j + b ∧ b ≤ i ∧ v*d ≤ j := by
  induction h with
  | nil => simp
  | copy _ _ ih => omega
  | put _ _ ih => rw [Nat.succ_mul]; omega

theorem sample : Offset 3 8 12 2 2 := .copy 6 (.put 1 (.put 1 .nil))

-- The count of true positions strictly below n.
def total (e : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n+1 => total e n + (if e n then 1 else 0)

def isMask (e : Nat → Bool) (w m : Nat) := ∀ i, i < m → (bit w i ↔ e i = true)

theorem low (w : Nat) (b : Bool) :
    bit (2*w+(if b then 1 else 0)) 0 ↔ b = true := by
  rw [bit_iff]
  cases b <;> simp <;> omega

theorem liftBit (w i : Nat) (b : Bool) :
    bit (2*w+(if b then 1 else 0)) (i+1) ↔ bit w i := by
  rw [bit_iff,bit_iff,Nat.pow_succ,Nat.mul_comm _ 2,← Nat.div_div_eq_div_mul]
  rw [show (2*w+(if b then 1 else 0)) / 2 = w by split <;> omega]

theorem mask (e : Nat → Bool) (m : Nat) : ∃ w, w < 2^m ∧ isMask e w m := by
  induction m generalizing e with
  | zero => exact ⟨0,by decide,fun i h => False.elim (Nat.not_lt_zero i h)⟩
  | succ m ih =>
    obtain ⟨w,l,h⟩ := ih (fun i => e (i+1))
    refine ⟨2*w+(if e 0 then 1 else 0),by rw [Nat.pow_succ]; split <;> omega,?_⟩
    intro i hi
    cases i with
    | zero => exact low w _
    | succ i => exact (liftBit w i _).trans (h i (by omega))

theorem inc (w i : Nat) :
    count w (i+1) = count w i ∨ count w (i+1) = count w i + 1 := by
  induction i generalizing w with
  | zero => rw [count,count,count]; omega
  | succ i ih =>
    have := ih (w/2)
    rw [count.eq_2 w (i+1),count.eq_2 w i]
    omega

theorem read {e : Nat → Bool} {w m : Nat} (h : isMask e w m)
    (i : Nat) (l : i ≤ m) : count w i = total e i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have p := h i l
    have a := ih (by omega)
    have u := inc w i
    unfold bit at p
    rw [total]
    by_cases b : e i = true
    · rw [if_pos b]; have := p.mpr b; omega
    · rw [if_neg b]; have g : ¬count w i < count w (i+1) := fun z => b (p.mp z); omega

theorem countMask {p m : Nat} (s : starts p m) (e : Nat → Bool) (u v : Nat)
    (hu : u ≤ v) (hv : v ≤ m) :
    (∃ w, w ≤ p ∧ isMask e w m) ∧
    ∀ w, isMask e w m → count w v - count w u = total e v - total e u := by
  obtain ⟨w,l,h⟩ := mask e m
  have z := s.1
  have a := Nat.pow_le_pow_of_le (by decide : 1 < 2) (show m ≤ 6*m-1 by omega)
  exact ⟨⟨w,Nat.le_trans (Nat.le_of_lt l) (Nat.le_trans a s.2),h⟩,
    fun _ g => by rw [read g v hv,read g u (Nat.le_trans hu hv)]⟩

-- For a canonical positive numeral start at 1 and append just
-- the remaining binary digits, using the same proof templates.
theorem positive {F : Type} {s : Xtab.System F} {mem : List Bool → F}
    {rule : Bool → F} {start limit : Nat} (t : Xtab.Templates s mem rule start limit)
    {p : Nat} (h : 0 < p) :
    ∃ bs n, 2^bs.length + Xtab.value bs = p ∧
      n ≤ start + p.log2 * (limit+12) ∧ Xtab.Proof s (mem bs) n := by
  have a := Nat.log2_self_le (Nat.ne_of_gt h)
  have l := Nat.lt_log2_self (n:=p)
  rw [Nat.pow_succ] at l
  obtain ⟨bs,u,v⟩ := Xtab.digits (p.log2) (p-2^p.log2) (by omega)
  obtain ⟨n,b,g⟩ := Xtab.writeWord t bs
  exact ⟨bs,n,by rw [u,v]; omega,u ▸ b,g⟩

end Words
