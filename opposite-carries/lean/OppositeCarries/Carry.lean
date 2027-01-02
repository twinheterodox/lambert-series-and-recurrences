module
public import OppositeCarries.Weight
public import Mathlib.Tactic.IntervalCases

@[expose] public section

namespace OppositeCarries
open Finset Filter
open scoped Classical Topology
noncomputable section

/-- Columns below three are padded with zeroes in both readings. -/
structure Valid (D : ℕ) (a : Row) : Prop where
  start : ∀ i < 3, a i = 0
  bound : ∀ i, a i ≤ D

def Message (b : ℕ) (e : Row) := Valid (b-1) e

def carry (b : ℕ) (a : Row) : ℕ → ℕ
  | 0 => 0
  | n+1 => (F a n + carry b a n) / b

def read (b : ℕ) (a : Row) : Row := fun n => (F a n + carry b a n) % b

def Realizes (b D : ℕ) (e : Row) (x : ℝ) :=
  ∃ a, Valid D a ∧ read b a = e ∧ value a b = x

def Universal (b D : ℕ) (x : ℝ) :=
  ∀ e, Message b e → Realizes b D e x

def Before (n : ℕ) (a a' : Row) := ∀ i < n, a i = a' i

def Strategy (b D k : ℕ) (x : ℝ) :=
  ∃ rule : Row → Row,
    (∀ e, Message b e → Valid D (rule e) ∧ read b (rule e) = e ∧ value (rule e) b = x) ∧
    ∀ e e' n, Message b e → Message b e' → Before (n+k+1) e e' → rule e n = rule e' n

def proper (a : Row) (n : ℕ) := ∑ d ∈ n.properDivisors, a d
def incoming (b : ℕ) (a : Row) (n : ℕ) := proper a n + carry b a n

variable {b D n m i j k d t : ℕ} {a a' e e' : Row} {x : ℝ}

lemma Valid.digits (h : Valid D a) : Digits (D+1) a :=
  ⟨h.start 0 (by decide),fun i => Nat.lt_succ_of_le (h.bound i)⟩

lemma Message.lt (hb : 2 ≤ b) (h : Message b e) (i : ℕ) : e i < b := by
  have := Valid.bound h i
  omega

lemma Strategy.universal (h : Strategy b D k x) : Universal b D x := by
  obtain ⟨r,hr,_⟩ := h
  exact fun e he => ⟨r e,hr e he⟩

lemma Before.symm (h : Before n a a') : Before n a' a :=
  fun i hi => (h i hi).symm

lemma Before.mono (h : Before n a a') (hm : m ≤ n) : Before m a a' :=
  fun i hi => h i (hi.trans_le hm)

lemma Before.succ (h : Before n a a') (he : a n = a' n) : Before (n+1) a a' := by
  intro i hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h'|rfl
  · exact h i h'
  · exact he

lemma split_F (a : Row) (hn : 0 < n) : F a n = a n + proper a n := by
  rw [F,← Nat.cons_self_properDivisors hn.ne',sum_cons,proper]

lemma F_eq (h : Before n a a') (hi : i < n) : F a i = F a' i := by
  apply sum_congr rfl
  intro j hj
  obtain ⟨hd,hp⟩ := Nat.mem_divisors.mp hj
  exact h j ((Nat.le_of_dvd (Nat.pos_of_ne_zero hp) hd).trans_lt hi)

lemma carry_eq (h : Before n a a') : carry b a n = carry b a' n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [carry, carry, F_eq h (by omega : n < n+1), ih (h.mono (by omega))]

lemma Before.read_eq (h : Before n a a') : Before n (read b a) (read b a') := by
  intro i hi
  rw [read,read,F_eq h hi,carry_eq (h.mono hi.le)]

lemma incoming_eq (h : Before n a a') : incoming b a n = incoming b a' n := by
  rw [incoming,incoming,carry_eq h]
  congr 1
  exact sum_congr rfl fun d hd => h d (Nat.mem_properDivisors.mp hd).2

lemma proper_next (hn : 2 ≤ n) (h : Before n a a') :
    proper a (n+1) = proper a' (n+1) := by
  apply sum_congr rfl
  intro j hj
  obtain ⟨hd,hl⟩ := Nat.mem_properDivisors.mp hj
  apply h
  by_contra! hh
  obtain rfl : j = n := by omega
  have := Nat.le_of_dvd (by decide : 0 < 1) ((Nat.dvd_add_right (dvd_refl j)).mp hd)
  omega

lemma next_eq (hn : 2 ≤ n) (h : Before n a a') (hd : a' n = a n + b) (hb : 2 ≤ b) :
    incoming b a' (n+1) = incoming b a (n+1) + 1 := by
  rw [incoming,incoming,proper_next hn h,carry,carry,split_F _ (by omega : 0 < n),
    split_F _ (by omega : 0 < n),hd,add_assoc (a n + b),add_assoc (a n) (proper a n),
    ← incoming,← incoming, incoming_eq h]
  rw [show a n + b + incoming b a' n = a n + incoming b a' n + b by omega,
    Nat.add_div_right _ (by omega : 0 < b),add_assoc]

lemma read_at (hn : 0 < n) : read b a n = (incoming b a n + a n) % b := by
  rw [read,split_F _ hn,incoming,add_assoc,add_comm (a n)]

lemma read_message (hb : 2 ≤ b) (ha : Valid D a) : Message b (read b a) := by
  constructor
  · have he : Before 3 a (fun _ => 0) := ha.start
    intro i hi
    rw [he.read_eq (b:=b) i hi]
    interval_cases i <;> simp [read,carry,F]
  · intro i
    exact Nat.le_pred_of_lt (Nat.mod_lt _ (by omega : 0 < b))

lemma separate (h : i ≡ j [MOD b]) (hlt : i < j) : i+b ≤ j := by
  have hv : b ∣ (j-i) := (Nat.modEq_iff_dvd' hlt.le).mp h
  have := Nat.le_of_dvd (by omega : 0 < j-i) hv
  omega

lemma mod_of_read (hn : 0 < n) (h : Before n a a') (he : read b a n = read b a' n) :
    a n ≡ a' n [MOD b] := by
  rw [read_at hn,read_at hn,incoming_eq h] at he
  exact Nat.ModEq.add_left_cancel' _ he

/-- The unique permitted digit in a block of b successive integers. -/
def pick (b k g t : ℕ) := k + (t + (b-1)*(g+k)) % b

lemma pick_range (hb : 2 ≤ b) (k g t : ℕ) : k ≤ pick b k g t ∧ pick b k g t < k+b :=
  ⟨Nat.le_add_right _ _,Nat.add_lt_add_left (Nat.mod_lt _ (by omega)) _⟩

lemma pick_ok (hb : 2 ≤ b) (ht : t < b) (k g : ℕ) : (g + pick b k g t) % b = t := by
  rw [pick,← add_assoc,Nat.add_mod_mod]
  have he : g+k+(t+(b-1)*(g+k)) = t + b*(g+k) := by
    calc
      _ = t + (b-1+1)*(g+k) := by ring
      _ = _ := by rw [show b-1+1=b by omega]
  rw [he,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt ht]

lemma pick_unique (hb : 2 ≤ b) (ht : t < b) {g : ℕ} (h₁ : k ≤ d) (h₂ : d < k+b)
    (he : (g+d)%b=t) : d = pick b k g t := by
  have h : d ≡ pick b k g t [MOD b] :=
    Nat.ModEq.add_left_cancel' g (he.trans (pick_ok hb ht k g).symm)
  obtain ⟨h₃,h₄⟩ := pick_range hb k g t
  rcases lt_trichotomy d (pick b k g t) with hh|hh|hh
  · have := separate h hh
    omega
  · exact hh
  · have := separate h.symm hh
    omega

def gen (f : ℕ → Row → ℕ) (n : ℕ) :=
  f n (fun i => if _h : i < n then gen f i else 0)
termination_by n

lemma gen_eq {f : ℕ → Row → ℕ} (h : ∀ n a a', Before n a a' → f n a = f n a') (n : ℕ) :
    gen f n = f n (gen f) := by
  conv => lhs; rw [gen]
  apply h
  exact fun i hi => dite_eq_left hi

end
end OppositeCarries
