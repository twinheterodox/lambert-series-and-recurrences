module
public import Patterns.Radix

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

namespace Prism
open E257.Box Real
open scoped Classical
variable {K c : ℕ}

def freq (a T : ℕ) : ℝ := ((min a T : ℕ):ℝ) / T
def delta (a T : ℕ) := freq a T - freq (a-T) T

lemma between (a T : ℕ) (ht : 0 < T) :
    0 ≤ freq a T ∧ freq a T ≤ 1 := by
  unfold freq
  exact ⟨by positivity,(div_le_one (by positivity)).mpr (Nat.cast_le.mpr (min_le_right _ _))⟩

lemma variance (a T : ℕ) (ht : 0 < T) :
    freq a T * (1-freq a T) ≤ delta a T ∧
    freq (a-T) T * (1-freq (a-T) T) ≤ delta a T := by
  unfold delta
  rcases le_total a T with h | h
  · rw [Nat.sub_eq_zero_of_le h,show freq 0 T = 0 by simp [freq]]
    constructor <;> nlinarith [(between a T ht).1]
  · rw [show freq a T = 1 by simp [freq,min_eq_right h,ht.ne']]
    constructor <;> nlinarith [(between (a-T) T ht).2]

lemma telescope (a T : ℕ) (ht : 0 < T) :
    delta a T = 2*(freq a T - freq a (2*T)) := by
  unfold delta freq
  have h : min a (2*T) = min a T + min (a-T) T := by omega
  rw [h]
  push_cast
  field_simp
  ring

lemma dyadic (a n : ℕ) :
    ∑ i ∈ range n, delta a (2^(i+1)) = 2*(freq a 2 - freq a (2^(n+1))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,telescope a _ (by positivity),pow_succ' _ (n+1)]
    ring

def size (c : ℕ) (p : Place K) :=
  if p.1.val < c ∨ (p.1.val < 2*c ∧ p.2.val+1 = levels K) then height p.2 else 1

lemma bounds (c : ℕ) (p : Place K) : 0 < size c p ∧ size c p ≤ height p.2 := by
  have := height_bounds p.2
  unfold size
  split <;> omega

lemma last (a n : ℕ) (ha : 2 ≤ a) (_hn : 0 < n) (hb : a ≤ 2^n) :
    (∑ i ∈ range n, delta a (2^(i+1))) + delta a (2^n) = 2 := by
  rw [dyadic,show freq a 2 = 1 by norm_num [freq,min_eq_right ha],pow_succ]
  unfold delta freq
  rw [min_eq_left hb,min_eq_left (by omega : a ≤ 2^n*2),Nat.sub_eq_zero_of_le hb]
  simp only [zero_min,Nat.cast_zero,zero_div,sub_zero,Nat.cast_mul,Nat.cast_ofNat]
  field_simp
  ring

lemma total (hc : 2*c ≤ copies K) (a : ℕ) (ha : 2 ≤ a) (hak : a ≤ 2*K) :
    ∑ p : Place K, delta a (size c p) = 2*c := by
  have hl : 0 < levels K := Nat.clog_pos (by decide : 1 < (2:ℕ)) (by omega)
  have hk : a ≤ 2^levels K :=
    (by omega : a ≤ 2*K+1).trans (Nat.le_pow_clog (by decide : 1 < (2:ℕ)) _)
  have h1 : delta a 1 = 0 := by
    simp [delta,freq,min_eq_right (by omega : 1 ≤ a),min_eq_right (by omega : 1 ≤ a-1)]
  have hh (i : Fin (levels K)) :
      ∑ j : Fin (copies K), delta a (size c (j,i)) =
        c * delta a (height i) +
          if i.val = levels K-1 then c * delta a (2^levels K) else 0 := by
    let d := if i.val = levels K-1 then 2*c else c
    have hd : d ≤ copies K := by unfold d; split <;> omega
    have eq (j : Fin (copies K)) :
        delta a (size c (j,i)) = if j.val < d then delta a (height i) else 0 := by
      unfold size d
      dsimp
      split_ifs <;> first | rfl | exact h1 | omega
    simp_rw [eq]
    rw [Fin.sum_univ_eq_sum_range (fun j => if j < d then delta a (height i) else 0),
      ← sum_filter,show (range (copies K)).filter (· < d) = range d by ext; simp; omega,
      sum_const,card_range,nsmul_eq_mul]
    by_cases he : i.val = levels K-1
    · rw [show height i = 2^levels K by unfold height; congr 1; omega]
      simp [d,he]; ring
    · simp [d,he]
  rw [Fintype.sum_prod_type,sum_comm]
  simp_rw [hh]
  rw [sum_add_distrib,← mul_sum,show ∑ i : Fin (levels K), delta a (height i) =
    ∑ i ∈ range (levels K), delta a (2^(i+1)) from Fin.sum_univ_eq_sum_range (fun i => delta a (2^(i+1))) (levels K)]
  let i₀ : Fin (levels K) := ⟨levels K-1,by omega⟩
  simp_rw [show ∀ i : Fin (levels K), i.val = levels K-1 ↔ i = i₀ from
    fun i => (Fin.ext_iff (a:=i) (b:=i₀)).symm]
  rw [sum_ite_eq',ite_eq_left (mem_univ _),← mul_add,last a _ ha hl hk,mul_comm]

end Prism

end Patterns
