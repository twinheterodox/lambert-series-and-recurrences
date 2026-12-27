module
public import Typical.Series

@[expose] public section

noncomputable section
namespace Typical
open Filter Topology Finset

variable {s : ℝ}

lemma less (hs : s ∈ Set.Ico (0:ℝ) 2) (n j : ℕ) :
    w s (n+j) ≤ w s n * u j := by
  have a := one_div_pos.mp (wp hs.2 (n+j))
  have b := one_div_pos.mp (wp hs.2 n)
  have c := mul_le_mul_of_nonneg_left
    (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=j)) hs.1
  unfold w u
  field_simp
  rw [show n+j+1=n+1+j by omega, pow_add _ (n+1) j]
  linarith

lemma half (hs : s ∈ Set.Ico (0:ℝ) 2) (n : ℕ) :
    w s (n+1) ≤ w s n / 2 := by
  simpa [show u 1 = 1/2 by norm_num [u],div_eq_mul_inv] using less hs n 1

lemma tail_double (hs : s ∈ Set.Ico (0:ℝ) 2) {p : ℕ} (hp : 0 < p) (n : ℕ) :
    tail (powers s p) n ≤ 2 * w s n ^ p := by
  have h : HasSum u 2 := by
    have s' : HasSum (fun i => u (i+1)) 1 := by simpa [add_comm] using usum 0
    apply (hasSum_nat_add_iff' 1 (f:=u)).mp
    simpa [show (2:ℝ)-1=1 by norm_num] using s'
  rw [mul_comm]
  apply hasSum_le _ ((wtP hs hp).tailSum n) (h.mul_left _)
  intro i
  change w s (n+i) ^ p ≤ w s n ^ p * u i
  apply (pow_le_pow_left₀ (wp hs.2 (n+i)).le (less hs n i) p).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_of_le_one (up i).le (u_le i) hp.ne')
    (pow_nonneg (wp hs.2 n).le _)

lemma gapP (hs : s ∈ Set.Ico (0:ℝ) 2) {p : ℕ} (hp : 0 < p) (n : ℕ) :
    s / 2 * (u (n+1)^p)^2 ≤ powers s p n - tail (powers s p) (n+1) := by
  have a := wp hs.2 n
  have b := wp hs.2 (n+1)
  have l := half hs n
  have diff : w s n - 2 * w s (n+1) = s * w s n * w s (n+1) := by
    have a' := one_div_pos.mp a
    have b' := one_div_pos.mp b
    unfold w
    field_simp
    rw [pow_succ _ (n+1)]
    ring
  have h1 : u (n+1)^p ≤ w s n ^ p :=
    pow_le_pow_left₀ (up _).le (wu hs n) _
  have h2 : u (n+1)^p ≤ 2 * w s (n+1) := by
    refine (pow_le_of_le_one (up _).le (u_le _) hp.ne').trans ?_
    linarith [step (n+1),wu hs (n+1)]
  have h3 := mul_le_mul_of_nonneg_left
    (mul_le_mul h1 h2 (pow_nonneg (up _).le _) (pow_nonneg a.le _))
    (div_nonneg hs.1 (by norm_num : (0:ℝ) ≤ 2))
  rw [sq]
  refine h3.trans ?_
  cases p with
  | zero => omega
  | succ k =>
    have hk := pow_le_pow_left₀ b.le (show w s (n+1) ≤ w s n by linarith) k
    have ht := tail_double hs hp (n+1)
    simp only [powers,pow_succ] at ht ⊢
    linarith only [congrArg (fun y => y * w s n ^ k) diff,ht,
      mul_le_mul_of_nonneg_right hk b.le]

lemma pw_one (s : ℝ) : powers s 1 = w s := by ext; simp [powers]

lemma strict_gap (hs : s ∈ shifts) (n : ℕ) : tail (w s) (n+1) < w s n := by
  have h := gapP (s:=s) ⟨hs.1.le,hs.2⟩ (p:=1) (by decide) n
  rw [pw_one] at h
  exact sub_pos.mp (lt_of_lt_of_le (mul_pos (half_pos hs.1) (pow_pos (pow_pos (up _) 1) 2)) h)

lemma injective (hs : s ∈ shifts) : Function.Injective (value s) := by
  intro A B e
  by_contra hn
  have ex : ∃ i, A i ≠ B i := Function.ne_iff.mp hn
  classical
  let i := Nat.find ex
  have h : ∀ j < i, A j = B j := fun j hj => not_not.mp (Nat.find_min ex hj)
  have ne : A i ≠ B i := Nat.find_spec ex
  have hf := wt (s:=s) ⟨hs.1.le,hs.2⟩
  change mass (w s) A = mass (w s) B at e
  have pos := strict_gap hs i
  cases hA : A i <;> cases hB : B i
  · exact ne (hA.trans hB.symm)
  · linarith [hf.separation h hA hB]
  · linarith [hf.separation (fun j hj => (h j hj).symm) hB hA]
  · exact ne (hA.trans hB.symm)

end Typical
