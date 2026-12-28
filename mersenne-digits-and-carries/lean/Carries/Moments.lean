module
public import Carries.RandomCount

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory Real
open scoped Classical
namespace Pool.Groups
variable {P K : ℕ} {s : Finset ℕ} (a : Groups K)

lemma block_size (P : ℕ) : Size (a.block P) (span a.pool * P) := by
  rintro _ hd
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hd
  rw [mul_comm]
  exact mul_dvd_mul_left _ (span_dvd (mem_powerset.mp (mem_filter.mp ht).1))

lemma block_square (ha : a.Primes) (hp : 0 < P) (v : ℕ) :
    atPos (a.block P) (P*v) ^2 ≤ (4:ℝ)^(a.hits v).card := by
  rw [atPos,block,sum_image (a.expt_inj ha hp),← sum_filter,a.restrict ha hp v,
    sum_const,nsmul_eq_mul,mul_one]
  have he := card_filter_le (a.hits v).powerset a.choose
  rw [card_powerset] at he
  calc
    _ ≤ ((2:ℝ)^(a.hits v).card)^2 := by gcongr; exact_mod_cast he
    _ = _ := by rw [← pow_mul,mul_comm,pow_mul]; norm_num

lemma second (ha : a.Primes) (hp : 0 < P) (hs : s ⊆ a.block P) :
    ∫ u, N s u ^2 ∂μ ≤ exp (3 * mass a.pool)/P := by
  have hz := span_pos ha
  have hl := mul_pos hz hp
  have hb := (a.block_size P).mono hs
  have hc : Cyl (span a.pool * P) (fun u => N s u ^2) :=
    fun _ _ he => congrArg (· ^ 2) (hb.cyl hl he)
  rw [sample_integral hc hl]
  simp only [N_nat (hb.pos hl)]
  let f := fun n => atPos s n ^ 2
  have he (n) (hn : ¬ P ∣ n) : f n = 0 := by
    rw [show f n = atPos s n ^ 2 from rfl, count_off (fun _ hd => (a.support ha (hs hd)).1) n hn]
    norm_num
  rw [sparse_exact hl (dvd_mul_left P (span a.pool)) he,Nat.mul_div_cancel _ hp]
  refine div_le_div_of_nonneg_right (le_trans (mean_mono ?_) (a.fourth_mean ha hz dvd_rfl))
    (by positivity)
  intro i _
  exact (pow_le_pow_left₀ (count_nonneg _ _) (count_mono hs (P*(i+1))) 2).trans
    (a.block_square ha hp _)

lemma mass_lower (hp : 0 < P) : mass a.pool/P ≤ mass (a.block P) := by
  have h : a.pool.image (P*·) ⊆ a.block P := by
    intro _ hd
    obtain ⟨p,hp',rfl⟩ := mem_image.mp hd
    exact a.single hp' _
  apply le_trans _ (show mass (a.pool.image (P*·)) ≤ mass (a.block P) from
    sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity))
  rw [mass,mass,sum_image (fun _ _ _ _ he => Nat.eq_of_mul_eq_mul_left hp he),sum_div]
  exact le_of_eq (sum_congr rfl fun i _ => by rw [Nat.cast_mul]; simp only [div_eq_mul_inv,mul_inv_rev]; ring)

end Pool.Groups

end Carries
