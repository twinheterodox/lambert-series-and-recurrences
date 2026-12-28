module
public import Carries.Events

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory Pool
open scoped Classical
variable {P X : ℕ} {f : ℕ → ℝ} {s t : Finset ℕ}

def sampleAt (P : ℕ) (f : ℕ → ℝ) (v : ℕ) := f (P*(v+1))

lemma sparse_sum (hf : ∀ n, ¬ P ∣ n → f n = 0) (X : ℕ) :
    ∑ m ∈ range X, f (m+1) = ∑ v ∈ range (X/P), sampleAt P f v := by
  induction X with
  | zero => simp
  | succ X ih =>
    rw [sum_range_succ,ih]
    by_cases h : P ∣ X+1
    · rw [Nat.succ_div_of_dvd h,sum_range_succ,sampleAt,← Nat.succ_div_of_dvd h,
        Nat.mul_div_cancel' h]
    rw [Nat.succ_div_of_not_dvd h,hf _ h,add_zero]

lemma sparse_mean (hf : ∀ n, ¬ P ∣ n → f n = 0) (X : ℕ) :
    mean X (fun m => f (m+1)) = mean X (test P) * mean (X/P) (sampleAt P f) := by
  rw [mean,sparse_sum hf,test_mean,mean]
  by_cases h : X/P = 0
  · simp [h]
  rw [div_mul_eq_mul_div,mul_div_cancel₀ _ (by exact_mod_cast h)]

lemma sparse_bound (hp : 0 < P) (hf : ∀ n, ¬ P ∣ n → f n = 0) {c : ℝ} (hc : 0 ≤ c)
    (hb : ∀ L, 0 < L → mean L (sampleAt P f) ≤ c) (X : ℕ) :
    mean X (fun m => f (m+1)) ≤ c/P := by
  rw [sparse_mean hf]
  by_cases h : X/P = 0
  · rw [h];simp [mean,div_nonneg hc]
  rw [div_eq_mul_one_div c,mul_comm c]
  exact (mul_le_mul_of_nonneg_left (hb _ (Nat.pos_of_ne_zero h))
    (by rw [test_mean]; positivity)).trans (mul_le_mul_of_nonneg_right (test_le hp X) hc)

lemma sparse_exact (hx : 0 < X) (hd : P ∣ X)
    (hf : ∀ n, ¬ P ∣ n → f n = 0) :
    mean X (fun m => f (m+1)) = mean (X/P) (sampleAt P f)/P := by
  rw [sparse_mean hf,test_exact hx hd,one_div,div_eq_inv_mul]

lemma count_off (hm : ∀ d ∈ s, P ∣ d) (n : ℕ) (hn : ¬ P ∣ n) : atPos s n = 0 :=
  sum_eq_zero fun _ hd => ite_eq_right (fun h => hn ((hm _ hd).trans h))

lemma count_nonneg (s : Finset ℕ) (n : ℕ) : 0 ≤ atPos s n :=
  sum_nonneg fun _ _ => by split <;> simp

lemma count_mono (h : s ⊆ t) (n) : atPos s n ≤ atPos t n :=
  sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by split <;> simp)

lemma count_mean (hs : Positive s) (X : ℕ) :
    mean X (fun m => atPos s (m+1)) ≤ mass s := by
  rw [show (fun m => atPos s (m+1)) = (fun m => ∑ d ∈ s, test d m) from rfl,
    mean_sum s X test]
  exact sum_le_sum fun d hd => test_le (hs _ hd) _

lemma count_mean_eq (hx : 0 < X) (h : ∀ d ∈ s, d ∣ X) :
    mean X (fun m => atPos s (m+1)) = mass s := by
  rw [show (fun m => atPos s (m+1)) = (fun m => ∑ d ∈ s, test d m) from rfl,
    mean_sum s X test]
  exact sum_congr rfl fun _ hd => test_exact hx (h _ hd)

end Carries
