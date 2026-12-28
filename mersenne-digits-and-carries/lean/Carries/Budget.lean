module
public import Carries.Prune

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open scoped Classical
def aim (P K n : ℕ) : ℝ := if P ∣ n then K else 0

namespace Pool.Groups
variable {K P Y X : ℕ} {E : Set ℕ} (a : Groups K)

lemma base_bound (s) : cost (base s) ≤ 1 := by
  unfold base; split
  · simp
  exact cost_power _

lemma bill (v) : cost (a.w v) ≤ cost K + a.loss v := by
  by_cases h : ∃ p ∈ a.gate, p ∣ v+1
  · have he : miss a.gate v = 0 := ite_eq_left h
    rw [a.w_eq,fee,he,mul_zero,zero_add]
    exact (cost_sub _ _).trans (add_le_add le_rfl
      ((cost_abs _).trans_eq (abs_of_nonneg (a.loss_nn _))))
  have he : miss a.gate v = 1 := ite_eq_right h
  rw [w,W,a.hit_miss a.gate_sub,he,sub_self,zero_mul,cost_zero]
  exact add_nonneg (cost_nonneg _) (a.loss_nn _)

lemma bill_normal (hg : a.Good Y (1/2)) (hp : 0 < P) (X) :
    mean X (fun m => cost (atPos (a.block P) (m+1))) ≤ (cost K+2)/P := by
  let f := fun n => cost (atPos (a.block P) n)
  have hf (n) (hn : ¬ P ∣ n) : f n = 0 := by
    unfold f
    rw [count_off (fun _ hd => (a.support hg.prime hd).1) n hn,cost_zero]
  apply sparse_bound hp hf (add_nonneg (cost_nonneg _) (by norm_num))
  intro L hl
  have ht (v) : sampleAt P f v ≤ 1+cost K+a.loss v := by
    unfold sampleAt f
    rw [a.block_count hg.prime hp,add_assoc]
    exact (cost_add _ _).trans (add_le_add (base_bound _) (a.bill _))
  apply (mean_mono (X := L) (fun i _ => ht i)).trans
  rw [mean_add,mean_const hl]
  linarith [hg.partial_mean _ hl]

lemma bill_random (hg : a.Good Y (1/2)) (hp : 0 < P) (hx : 0 < X)
    (hd : span a.pool * P ∣ X) :
    mean X (fun m => cost (atPos (a.block P) (m+1)-aim P K (m+1))) ≤ 2/P := by
  let f := fun n => cost (atPos (a.block P) n-aim P K n)
  have hf (n) (hn : ¬ P ∣ n) : f n = 0 := by
    unfold f aim
    rw [count_off (fun _ hd' => (a.support hg.prime hd').1) n hn,ite_eq_right hn,
      sub_zero,cost_zero]
  have hpx : P ∣ X := (dvd_mul_left _ _).trans hd
  rw [sparse_exact hx hpx hf]
  have ht (v) : sampleAt P f v ≤ 1+a.fee v := by
    unfold sampleAt f aim
    rw [a.block_count hg.prime hp,ite_eq_left (dvd_mul_right _ _),
      show a.W (a.hits (v+1)) = _ from a.w_eq v,show ∀ x : ℝ, x+(K-a.fee v)-K = x + -a.fee v by intro; ring]
    apply (cost_add _ _).trans
    exact add_le_add (base_bound _) ((cost_abs _).trans_eq (by
      rw [abs_neg,abs_of_nonneg (a.fee_nn _)]))
  have hl := Nat.div_pos (Nat.le_of_dvd hx hpx) hp
  refine div_le_div_of_nonneg_right ((mean_mono (fun i _ => ht i)).trans ?_) (by positivity)
  rw [mean_add,mean_const hl]
  have hs : span a.pool ∣ X/P := by
    apply (mul_dvd_mul_iff_right hp.ne').mp
    rwa [Nat.div_mul_cancel hpx]
  linarith [hg.full _ hl hs]

end Pool.Groups

end Carries
