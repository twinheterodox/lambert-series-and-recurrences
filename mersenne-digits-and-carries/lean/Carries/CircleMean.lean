module
public import Carries.Realize

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory Pool
open scoped Classical

variable {s : Finset ℕ} {X m : ℕ}

lemma rho_sum {ι : Type} (s : Finset ι) (f : ι → ℝ) :
    ρ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, ρ (f i) := by
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (rho_add _ _).trans (add_le_add le_rfl ih)

lemma rho_col (c i X : ℕ) :
    ∑ m ∈ range X, ρ (2^m*(q i*c)) ≤ ∑ j ∈ range i, ρ (q (j+1)*c) := by
  induction i generalizing X with
  | zero =>
    have he (m : ℕ) : ρ (2^m*c) = 0 := by
      rw [ρ,show (2:ℝ)^m*c = ↑((2:ℕ)^m*c) by norm_cast,wrap_nat,norm_zero]
    simp [q,he]
  | succ i ih =>
    cases X with
    | zero => rw [sum_range_zero]; exact sum_nonneg fun _ _ => rho_nonneg _
    | succ X =>
      have he (m : ℕ) : 2^(m+1)*(q (i+1)*c) = 2^m*(q i*c) := by
        rw [pow_succ,q,pow_succ,q]; ring
      rw [sum_range_succ',sum_range_succ]
      simp only [he,pow_zero,one_mul]
      linarith [ih X]

lemma rho_cost (s : Finset ℕ) (i X : ℕ) :
    ∑ m ∈ range X, ρ (2^(m+1)*(q (i+1)*sums s i)) ≤ cost (sums s i) := by
  have he (m : ℕ) : 2^(m+1)*(q (i+1)*sums s i) = 2^m*(q i*sums s i) := by
    rw [pow_succ,q,pow_succ,q]; ring
  simp only [he]
  rw [sums,← count_eq (Nat.succ_ne_zero i)]
  exact (rho_col (count ↑s (i+1)) i X).trans ((cost_series (count ↑s (i+1))).sum_le_tsum (range i) fun _ _ => rho_nonneg _)

def phaseRadius (y : ℝ) (m : ℕ) := ρ (2^(m+1)*y)

lemma rho_trunc (s : Finset ℕ) (X) :
    mean X (phaseRadius (truncVal (sums s) (3*X))) ≤
      3 * mean (3*X) (fun n => cost (sums s n)) := by
  have hb : (∑ m ∈ range X, phaseRadius (truncVal (sums s) (3*X)) m) ≤
      ∑ i ∈ range (3*X), cost (sums s i) := by
    unfold phaseRadius truncVal
    simp only [mul_sum]
    apply (sum_le_sum (s := range X) (fun m _ =>
      rho_sum (range (3*X)) (fun i => 2^(m+1)*(q (i+1)*sums s i)))).trans
    rw [sum_comm]
    exact sum_le_sum fun i _ => rho_cost s i X
  refine (div_le_div_of_nonneg_right hb (by positivity : 0 ≤ (X:ℝ))).trans_eq ?_
  rw [mean,Nat.cast_mul,Nat.cast_ofNat]
  ring_nf

lemma rho_read (hs : Positive s) (hx : 0 < X) :
    mean X (phaseRadius (value s)) ≤ 3 * mean (3*X) (fun n => cost (sums s n)) + residue X := by
  have hb : mean X (phaseRadius (value s)) ≤
      mean X (fun m => phaseRadius (truncVal (sums s) (3*X)) m + residue X) := by
    refine mean_mono fun m hm => ?_
    rw [phaseRadius,phaseRadius,read_values s hs (3*X),mul_add]
    have hn := sum_nonneg (s := s) (fun d hd => (rest_bounds (hs d hd) (3*X)).1)
    refine (rho_add _ _).trans (add_le_add le_rfl ((rho_abs _).trans ?_))
    rw [abs_of_nonneg (mul_nonneg (by positivity) hn)]
    exact shifted_rest s hs hm
  rw [mean_add,mean_const hx] at hb
  exact hb.trans (add_le_add (rho_trunc s X) le_rfl)

end Carries
