module
public import Typical.Basic

@[expose] public section

noncomputable section
namespace Typical
open Filter Topology Finset

def pick (f : ℕ → ℝ) (A : Bits) (i : ℕ) := if A i then f i else 0
def mass (f : ℕ → ℝ) (A : Bits) := ∑' i, pick f A i
def pre (f : ℕ → ℝ) (A : Bits) (n : ℕ) := ∑ i ∈ range n, pick f A i
def tail (f : ℕ → ℝ) (n : ℕ) := ∑' j, f (n+j)
def cut (A : Bits) (n : ℕ) : Bits := fun i => if i < n then A i else false
def powers (s : ℝ) (p : ℕ) (i : ℕ) := w s i ^ p

structure Weights (f : ℕ → ℝ) : Prop where
  pos : ∀ i, 0 < f i
  sum : Summable f

variable {f : ℕ → ℝ}

lemma pre_step (A : Bits) (n : ℕ) : pre f A (n+1) = pre f A n + pick f A n :=
  sum_range_succ _ _

lemma pre_eq {A B : Bits} {n : ℕ} (h : ∀ i < n, A i = B i) :
    pre f A n = pre f B n := by
  apply sum_congr rfl
  intro i hi
  simp only [pick,h i (mem_range.mp hi)]

namespace Weights

variable (hf : Weights f)
include hf

lemma pick_range (A : Bits) (i : ℕ) : pick f A i ∈ Set.Icc (0:ℝ) (f i) := by
  unfold pick
  split <;> simp [(hf.pos i).le]

lemma selected (A : Bits) : Summable (pick f A) :=
  Summable.of_nonneg_of_le (fun i => (hf.pick_range A i).1)
    (fun i => (hf.pick_range A i).2) hf.sum

lemma tailSum (n : ℕ) : HasSum (fun j => f (n+j)) (tail f n) := by
  apply Summable.hasSum
  simpa only [add_comm n] using (summable_nat_add_iff n).mpr hf.sum

lemma tail_pos (n : ℕ) : 0 < tail f n :=
  (hf.tailSum n).summable.tsum_pos (fun _ => (hf.pos _).le) 0 (hf.pos _)

lemma tail_step (n : ℕ) : tail f n = f n + tail f (n+1) := by
  rw [tail, (hf.tailSum n).summable.tsum_eq_zero_add]
  simp only [Nat.add_zero,tail,add_assoc,add_comm 1]

lemma split (A : Bits) (n : ℕ) : mass f A = pre f A n + tail (pick f A) n := by
  simp only [mass,pre,tail,add_comm n]
  exact ((hf.selected A).sum_add_tsum_nat_add n).symm

lemma bounds (A : Bits) (n : ℕ) :
    pre f A n ≤ mass f A ∧ mass f A ≤ pre f A n + tail f n := by
  rw [hf.split A n]
  have h : Summable (fun j => pick f A (n+j)) := by
    simpa only [add_comm n] using (summable_nat_add_iff n).mpr (hf.selected A)
  exact ⟨le_add_of_nonneg_right (tsum_nonneg fun j => (hf.pick_range A _).1),
    add_le_add_right (h.tsum_le_tsum (fun j => (hf.pick_range A _).2)
      (hf.tailSum n).summable) _⟩

lemma total (A : Bits) : mass f A ∈ Set.Icc (0:ℝ) (tail f 0) := by
  simpa [pre, Set.mem_Icc] using hf.bounds A 0

lemma mass_cut (A : Bits) (n : ℕ) : mass f (cut A n) = pre f A n := by
  rw [hf.split _ n,pre_eq (A := cut A n) (B := A) (n := n)
    (fun i hi => by simp [cut,hi])]
  simp [tail,pick,cut]

lemma separation {A B : Bits} {n : ℕ} (e : ∀ i < n, A i = B i)
    (ha : A n = false) (hb : B n = true) :
    f n - tail f (n+1) ≤ mass f B - mass f A := by
  have a := (hf.bounds A (n+1)).2
  have b := (hf.bounds B (n+1)).1
  simp only [pre_step,pre_eq e,pick,ha,hb,Bool.false_eq_true,↓reduceIte] at a b
  linarith

end Weights

theorem wtP {s : ℝ} (hs : s ∈ Set.Ico (0:ℝ) 2) {p : ℕ} (hp : 0 < p) :
    Weights (powers s p) := by
  have pos (i : ℕ) : 0 < powers s p i := pow_pos (wp hs.2 i) p
  refine ⟨pos,Summable.of_nonneg_of_le (fun i => (pos i).le) ?_
    (((geom 0 p hp).summable).mul_left ((2/(2-s))^p))⟩
  intro i
  simpa only [powers,mul_pow,Nat.zero_add,add_comm 1 i] using
    pow_le_pow_left₀ (wp hs.2 i).le
      (w_bound (show s ∈ Set.Icc 0 s from ⟨hs.1,le_rfl⟩) hs.2 i) p

theorem wt {s : ℝ} (hs : s ∈ Set.Ico (0:ℝ) 2) : Weights (w s) := by
  simpa only [show powers s 1 = w s by ext i; simp [powers]] using wtP hs (p:=1) (by decide)

theorem tailP {s b : ℝ} (hs : s ∈ Set.Icc (0:ℝ) b) (hb : b < 2)
    {p : ℕ} (hp : 0 < p) (n : ℕ) :
    tail (powers s p) n ≤ (2/(2-b))^p * (u n ^ p / (2^p-1)) := by
  have h := hs.2.trans_lt hb
  apply hasSum_le _ ((wtP ⟨hs.1,h⟩ hp).tailSum n) ((geom n p hp).mul_left _)
  intro i
  simpa only [powers,mul_pow,add_assoc,add_comm i 1] using
    pow_le_pow_left₀ (wp h (n+i)).le (w_bound hs hb (n+i)) p

end Typical
