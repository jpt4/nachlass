/-
The numerical statements transferred by elementarity in README.txt,
section 2. The standard part and the union over standard n are external.
-/
import Quotients
set_option autoImplicit false

namespace InitialSegment
open Standard

def block (a n x : Nat) := x < 2^(n*a)

theorem product {a m n x u : Nat} (hx : block a m x) (hu : block a n u) :
    block a (m+n) (x*u) := by
  unfold block at *
  rw [Nat.add_mul,Nat.pow_add]
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.le_of_lt hx))
    (Nat.mul_lt_mul_of_pos_left hu (Nat.pow_pos (by decide)))

theorem sum {a n x u : Nat} (ha : 1 ≤ a) (hx : block a n x) (hu : block a n u) :
    block a (n+1) (x+u) := by
  unfold block at *
  rw [Nat.add_mul,Nat.one_mul,Nat.pow_add]
  have h := Nat.pow_le_pow_of_le (by decide : 1 < 2) ha
  rw [Nat.pow_one] at h
  have t := Nat.mul_le_mul_left (2^(n*a)) h
  omega

theorem length_le {a n x : Nat} (hx : block a n x) : bits x ≤ n*a :=
  (bits_spec x).2 _ hx

theorem length_power (a : Nat) : bits (2^a) = a+1 := by
  rw [bits,if_neg (Nat.ne_of_gt (Nat.pow_pos (by decide))),Nat.log2_two_pow]

theorem small_arg {a n x u r : Nat} (ha : 1 ≤ a) (hn : 1 ≤ n)
    (small : bits x ≤ r) (hu : block a n u) :
    ∃ z, block a ((r+1)*n) z ∧ exactTest bits x u z := by
  let t := bits x * max 1 (bits u)
  have room : t ≤ ((r+1)*n)*a := by
    have := length_le hu
    have : 1 ≤ n*a := Nat.mul_pos hn ha
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul (by omega) (by omega)
  have h : ∃ z, bits z = t := by
    by_cases zero : t = 0
    · exact ⟨0,by simp [bits,zero]⟩
    exact ⟨2^(t-1),by rw [length_power]; omega⟩
  obtain ⟨z,hz⟩ := h
  refine ⟨z,?_,?_⟩
  · exact Nat.le_trans (bits_spec z).1
      (Nat.pow_le_pow_of_le (by decide) (hz.symm ▸ room))
  · rw [exactTest,hz,divide]
    unfold t
    split
    · rename_i e; simp [e]
    · rename_i e
      rw [Nat.max_eq_right (show 1 ≤ bits u by omega),Nat.mul_div_cancel _ (by omega)]

theorem large_arg {a n x z : Nat} (large : n < bits x) (hz : block a n z) :
    ¬exactTest bits x (2^a) z := by
  intro e
  rw [exactTest,length_power,divide,if_neg (by omega)] at e
  have h := (Nat.le_div_iff_mul_le (show 0 < a+1 by omega)).mp (Nat.le_of_eq e)
  have lt := Nat.mul_lt_mul_of_pos_right large (show 0 < a+1 by omega)
  have := length_le hz
  rw [Nat.mul_succ n a] at lt
  omega

theorem special (a : Nat) : growth 1 (2^a-1) = 2^((2*a)*(2*a)) := by
  rw [growth,growth,Nat.sub_add_cancel (Nat.pow_pos (by decide)),Nat.log2_two_pow]

theorem outside {a n : Nat} (h : n < a) :
    ¬block a n (growth 1 (2^a-1)) := by
  rw [block,special]
  exact Nat.not_lt_of_le (Nat.pow_le_pow_of_le (by decide)
    (Nat.mul_le_mul (by omega) (by omega)))

set_option exponentiation.threshold 512 in
theorem counterexample :
    growth 1 63 = 2^144 ∧ growth 1 63 < 2^315 ∧ 2^315 < (63:Nat)^63 := by
  have g : growth 1 63 = 2^144 := special 6
  rw [g]
  exact ⟨rfl,by decide,by decide⟩

end InitialSegment
