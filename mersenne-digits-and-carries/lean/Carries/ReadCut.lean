module
public import Carries.WeightedMean

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open scoped Classical
variable {A : Set ℕ} {m p : ℕ}

def segment (A : Set ℕ) (m J : ℕ) :=
  ∑ i ∈ range J, q (i+1) * count A (m+(i+1))

lemma ordinary_agree (A : Set ℕ) {r n : ℕ} (hr : 0 < r) (h : r ≤ n) :
    number A n r = count A r := by
  apply le_antisymm (number_le_count A n hr)
  rw [← number_nat A hr]
  exact number_mono h _

lemma read_split (A m) : ∃ z : ℕ,
    2^m * truncVal (sums (portion A (m+m))) (m+m) = z + segment A m m := by
  let s := portion A (m+m)
  let z := ∑ i ∈ range m, 2^(m-(i+1)) * count (↑s) (i+1)
  refine ⟨z,?_⟩
  rw [truncVal,sum_range_add,mul_add,mul_sum,mul_sum]
  congr 1
  · unfold z
    rw [Nat.cast_sum]
    refine sum_congr rfl fun i hi => ?_
    have h := mem_range.mp hi
    rw [sums,← count_eq (Nat.succ_ne_zero i),← mul_assoc,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    congr 1
    rw [q_eq,mul_one_div,div_eq_iff (by positivity),← pow_add,Nat.sub_add_cancel h]
  refine sum_congr rfl fun i hi => ?_
  have h := mem_range.mp hi
  rw [sums,← N_nat (portion_pos _ _),← number_eq,Nat.add_assoc,
    ordinary_agree A (by omega) (by omega),← mul_assoc,q_shift]

def cutError (m : ℕ) := (4*(m:ℝ)+8)*q m

lemma cutError_zero : Tendsto cutError atTop (𝓝 0) := by
  have h := tendsto_self_mul_const_pow_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  change Tendsto (fun m : ℕ => (4*(m:ℝ)+8)*q m) atTop (𝓝 0)
  simpa only [mul_zero,add_zero,add_mul,mul_assoc,q]
    using (h.const_mul 4).add (q_zero.const_mul 8)

lemma read_error (hp : ∀ d ∈ A, 0 < d) (m : ℕ) :
    ∃ z : ℕ, |2^m*x A - (z+segment A m m)| ≤ cutError m := by
  obtain ⟨z,hz⟩ := read_split A m
  let s := portion A (m+m)
  have hs := portion_pos A (m+m)
  have hl : value s ≤ x A := value_le fun _ h => (in_portion.mp h).2
  have hu : x A ≤ value s + 4*q (m+m) := tail_bound fun i hi ha =>
    in_portion.mpr ⟨⟨hp i ha,(mem_range.mp hi).le⟩,ha⟩
  have he := read_values s hs (m+m)
  have hh : 0 ≤ ∑ d ∈ s, rest d (m+m) := sum_nonneg fun d hd => (rest_bounds (hs d hd) _).1
  have hb := rest_total s hs (m+m)
  have h : |x A - truncVal (sums s) (m+m)| ≤ (4*(m:ℝ)+8)*q (m+m) := by
    rw [abs_of_nonneg (by linarith : 0 ≤ x A - truncVal (sums s) (m+m))]
    rw [Nat.cast_add] at hb
    linarith
  refine ⟨z,?_⟩
  rw [← hz,← mul_sub,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (2:ℝ)^m)]
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ (2:ℝ)^m)).trans_eq
    (by rw [mul_left_comm,q_shift]; rfl)

lemma rational_error (hp : ∀ d ∈ A, 0 < d) {z : ℤ} (hz : (p:ℝ)*x A = z) (m : ℕ) :
    ρ (p*segment A m m) ≤ p*cutError m := by
  obtain ⟨n,hn⟩ := read_error hp m
  let k := (2:ℤ)^m*z - p*(n:ℤ)
  have he : p*segment A m m = k - p*(2^m*x A - (n+segment A m m)) := by
    unfold k; push_cast; rw [← hz]; ring
  rw [he]
  apply (rho_sub _ _).trans
  rw [ρ,wrap_int,norm_zero,zero_add]
  apply (rho_abs _).trans
  rw [abs_mul,Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left hn (by positivity)

end Carries
