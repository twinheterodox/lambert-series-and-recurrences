module
public import Typical.Probability

@[expose] public section

noncomputable section
namespace Typical
open Filter Topology Finset

def count (k : ℕ) := (2 * 2^k + 1) / 3

lemma count_eq (k : ℕ) :
    (count k : ℝ) = (2 * 2^k + (-1:ℝ)^k) / 3 := by
  have p (i : ℕ) : 3*count i + 1 = 2 * 2^i ∨ 3*count i = 2 * 2^i + 1 := by
    induction i with
    | zero => decide
    | succ i ih =>
      unfold count at *
      rw [pow_succ]
      omega
  induction k with
  | zero => norm_num [count]
  | succ k ih =>
    have a := p k
    have e : count (k+1) + count k = 2*2^k := by
      unfold count at *
      rw [pow_succ]
      omega
    have h : (count (k+1):ℝ) + count k = 2*2^k := by exact_mod_cast e
    rw [pow_succ,pow_succ]
    linarith

lemma count_good (k : ℕ) (r : Fin (2^k)) :
    v ⟨k,r⟩ < 2 ↔ r.val < count k := by
  have a : v ⟨k,r⟩ < 2 ↔ 3*(2*r.val+1) < 2*2^(k+1) := by
    simp only [v,deficit,u]
    field_simp
    norm_cast
  rw [a,pow_succ]
  unfold count
  omega

lemma odds_sum (n : ℕ) : (∑ i ∈ range n, (2*(i:ℝ)+1)) = (n:ℝ)^2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ,ih]; push_cast; ring

lemma row (k : ℕ) : (∑' r : Fin (2^k), amount ⟨k,r⟩) = 6 * q k ^ 3 * (count k : ℝ)^2 := by
  let f (i : ℕ) := if i < count k then 6 * q k ^ 3 * (2*(i:ℝ)+1) else 0
  have he (r : Fin (2^k)) : amount ⟨k,r⟩ = f r.val := by
    simp only [amount,count_good]
    unfold f v deficit q
    split <;> ring
  rw [tsum_fintype,sum_congr rfl (fun i _ => he i),Fin.sum_univ_eq_sum_range f,
    ← odds_sum,mul_sum]
  have hn : count k ≤ 2^k := by unfold count; omega
  have h : ∑ i ∈ range (count k), f i = ∑ i ∈ range (2^k), f i := by
    apply sum_subset (range_mono hn)
    intro i _ hi
    simp only [mem_range] at hi
    simp [f,hi]
  rw [← h]
  exact sum_congr rfl (fun i hi => by simp [f,mem_range.mp hi])

lemma row_eq (k : ℕ) :
    (∑' r : Fin (2^k), amount ⟨k,r⟩) =
      (2/3) * (q k + 2*((-1:ℝ)^k * q k ^ 2) + q k ^ 3) := by
  have h : ((-1:ℝ)^k)^2 = 1 := by rw [pow_right_comm]; norm_num
  rw [row,count_eq,q,u]
  field_simp
  rw [pow_succ (2:ℝ) k]
  linarith only [h]

lemma alternating :
    HasSum (fun k : ℕ => (-1:ℝ)^k * q k ^ 2) (1/5) := by
  have h := (hasSum_geometric_of_abs_lt_one (r:=-1/4) (by norm_num)).mul_left (1/4)
  norm_num at h
  refine h.congr_fun fun k => ?_
  rw [q,u,pow_succ (2:ℝ) k,show -(1/4:ℝ)=(-1)/4 by norm_num,div_pow _ (4:ℝ) k,
    show (4:ℝ) = 2^2 by norm_num,pow_right_comm (2:ℝ) 2 k]
  field_simp

lemma sum_amount : (∑' l, amount l) = 36/35 := by
  have h := qfull 3 (by decide)
  norm_num at h
  have a := ((qsum.add (alternating.mul_left 2)).add h).mul_left (2/3)
  rw [amount_sum.tsum_sigma]
  simp only [row_eq]
  convert a.tsum_eq using 1
  norm_num

/-- Theorem 2, with normalized Lebesgue measure. -/
theorem one_failure :
    Tendsto (fun m : ℕ => (4:ℝ)^m * prob (miss m)) atTop (𝓝 (18/35)) := by
  have h := prob_limit {0}
  have a (m : ℕ) : trial {0} m = miss m := by simp [trial]
  have b : ∑' j, weight {0} j = 1 := by simp [weight]
  rw [b,sum_amount,show (1:ℝ)*(36/35)/2=18/35 by norm_num] at h
  simpa only [a] using h

theorem later_failure :
    Tendsto (fun m : ℕ => (4:ℝ)^m * prob (⋃ j : ℕ, miss (m+j))) atTop (𝓝 (24/35)) := by
  have h := prob_limit Set.univ
  have a (m : ℕ) : trial Set.univ m = ⋃ j : ℕ, miss (m+j) := by simp [trial]
  have b : ∑' j, weight Set.univ j = 4/3 := by simpa [weight] using u2sum.tsum_eq
  rw [b,sum_amount,show (4:ℝ)/3*(36/35)/2=24/35 by norm_num] at h
  simpa only [a] using h

end Typical
