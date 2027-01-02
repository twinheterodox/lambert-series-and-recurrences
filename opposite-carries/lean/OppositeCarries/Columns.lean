module
public import OppositeCarries.Carry

@[expose] public section

namespace OppositeCarries
open Finset Filter
open scoped Classical Topology
noncomputable section

variable {a a' : Row} {N b n D : ℕ}

def leftSum (b : ℕ) (a : Row) (n : ℕ) :=
  ∑ i ∈ range (n+1), F a i * b^(n-i)

def rightSum (b : ℕ) (a : Row) (n : ℕ) :=
  ∑ i ∈ range (n+1), F a i * b^i

lemma left_step (b : ℕ) (a : Row) (n : ℕ) :
    leftSum b a (n+1) = b * leftSum b a n + F a (n+1) := by
  rw [leftSum,sum_range_succ,leftSum,mul_sum,Nat.sub_self,pow_zero,mul_one]
  congr 1
  apply sum_congr rfl
  intro i hi
  have := mem_range.mp hi
  rw [show n+1-i=n-i+1 by omega,pow_succ]
  ring

lemma right_step (b : ℕ) (a : Row) (n : ℕ) :
    rightSum b a (n+1) = rightSum b a n + F a (n+1)*b^(n+1) :=
  sum_range_succ _ _

lemma margin_eq (hb : 2 ≤ b) (ha : Valid D a) (n : ℕ) :
    (b:ℝ)^n * value a b = leftSum b a n + tail a b n := by
  induction n with
  | zero => simp [initial,leftSum,F]
  | succ n ih =>
    rw [left_step,pow_succ',mul_assoc,ih]
    push_cast
    linarith [(as_bound hb ha.digits).step n]

lemma margin (hb : 2 ≤ b) (ha : Valid D a) (n : ℕ) :
    (leftSum b a n:ℝ) ≤ (b:ℝ)^n * value a b ∧
    (b:ℝ)^n * value a b ≤ leftSum b a n + ((n:ℝ)+2)*(D+1) := by
  rw [margin_eq hb ha n]
  have ht := tail_bound hb ha.digits n
  push_cast at ht
  refine ⟨le_add_of_nonneg_right ?_,add_le_add_right ht _⟩
  rw [← ((as_bound hb ha.digits).tail_series n).tsum_eq]
  exact tsum_nonneg (fun i => by positivity)

lemma right_split (b : ℕ) (a : Row) (n : ℕ) :
    rightSum b a n = (∑ i ∈ range (n+1), read b a i*b^i) + carry b a (n+1)*b^(n+1) := by
  induction n with
  | zero => simp [rightSum,read,carry,F]
  | succ n ih =>
    rw [right_step,ih,sum_range_succ _ (n+1),pow_succ b (n+1)]
    have he : read b a (n+1)+b*carry b a (n+1+1) = F a (n+1) + carry b a (n+1) :=
      Nat.mod_add_div _ _
    rw [show carry b a (n+1+1)*(b^(n+1)*b) = b*carry b a (n+1+1)*b^(n+1) by ring,
      add_assoc _ (read b a (n+1)*_),← add_mul (read b a (n+1)),he]
    ring

lemma right_digit (hb : 2 ≤ b) (hn : n ≤ N) :
    rightSum b a N / b^n % b = read b a n := by
  induction N,hn using Nat.le_induction with
  | base =>
    cases n with
    | zero => simp [rightSum,read,carry,F]
    | succ n =>
      have hp : 0 < b^(n+1) := pow_pos (by omega) _
      have hl : ∑ i ∈ range (n+1), read b a i*b^i < b^(n+1) := by
        suffices ∀ j, ∑ i ∈ range j, read b a i*b^i < b^j from this _
        intro j
        induction j with
        | zero => simp
        | succ j ih =>
          have ht : read b a j + 1 ≤ b := Nat.mod_lt _ (by omega)
          rw [sum_range_succ,pow_succ]
          nlinarith [Nat.mul_le_mul_right (b^j) ht]
      rw [right_step,right_split b a n,add_assoc,← add_mul,mul_comm _ (b^(n+1)),
        Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt hl,zero_add,add_comm]
      rfl
  | succ j hj ih =>
    rw [right_step,show j+1=n+(j+1-n) by omega,pow_add,
      show n+(j+1-n)=j+1 by omega,show j+1-n = j-n+1 by omega,pow_succ,
      show F a (j+1)*(b^n*(b^(j-n)*b)) = b^n*(F a (j+1)*b^(j-n)*b) by ring,
      Nat.add_mul_div_left _ _ (pow_pos (by omega : 0 < b) _),Nat.add_mul_mod_self_right,ih]

def back (b N : ℕ) (a : Row) : ℕ → ℕ
  | 0 => 0
  | j+1 => (F a (N-j) + back b N a j)/b

def boundary (rev : Bool) (b N : ℕ) (a : Row) (i : ℕ) :=
  if rev then back b N a (N+1-i) else carry b a i

def out (rev : Bool) (b N : ℕ) (a : Row) (i : ℕ) :=
  if rev then leftSum b a N / b^(N-i) % b else read b a i

def enter (rev : Bool) (i : ℕ) := if rev then i+1 else i
def leave (rev : Bool) (i : ℕ) := if rev then i else i+1

lemma back_eq (hb : 2 ≤ b) (hj : n ≤ N) :
    leftSum b a N / b^n = leftSum b a (N-n) + back b N a n := by
  induction n with
  | zero => simp [back]
  | succ n ih =>
    rw [pow_succ,← Nat.div_div_eq_div_mul,ih (by omega),back,
      show N-n = N-(n+1)+1 by omega,left_step,add_assoc,
      Nat.mul_add_div (by omega : 0 < b)]

lemma column (hb : 2 ≤ b) (hi : 0 < n) (hn : n ≤ N) (rev : Bool) :
    F a n + boundary rev b N a (enter rev n) =
      out rev b N a n + b * boundary rev b N a (leave rev n) := by
  cases rev with
  | false => exact (Nat.mod_add_div _ _).symm
  | true =>
    simp only [enter,leave,boundary,out,ite_true,back_eq hb (by omega : N-n ≤ N),
      Nat.add_sub_add_right,Nat.sub_sub_self hn]
    rw [show N+1-n = N-n+1 by omega,back,Nat.sub_sub_self hn]
    cases n with
    | zero => omega
    | succ n =>
      rw [left_step,add_assoc,Nat.mul_add_mod]
      exact (Nat.mod_add_div _ _).symm

lemma boundary_le (hb : 2 ≤ b) (ha : Valid D a) (hn : n ≤ N+1) (rev : Bool) :
    boundary rev b N a n ≤ (N+1)*(D+1) := by
  have aux (i t : ℕ) (hi : i ≤ N) (ht : t ≤ (N+1)*(D+1)) :
      (F a i+t)/b ≤ (N+1)*(D+1) := by
    have hf := (div_bound ha.digits i).trans (Nat.mul_le_mul_right (D+1) (show i ≤ N+1 by omega))
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < b)]
    nlinarith [Nat.mul_le_mul_left ((N+1)*(D+1)+1) hb]
  cases rev with
  | false =>
    change carry b a n ≤ _
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => exact aux _ _ (by omega : n ≤ N) (ih (by omega))
  | true =>
    change back b N a (N+1-n) ≤ _
    suffices ∀ j, back b N a j ≤ (N+1)*(D+1) from this _
    intro j
    induction j with
    | zero => exact Nat.zero_le _
    | succ j ih => exact aux _ _ (Nat.sub_le N j) ih

end
end OppositeCarries
