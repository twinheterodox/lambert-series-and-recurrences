module
public import Carries.Law

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open Pool
open scoped Classical

theorem shift_test {X d j : ℕ} (hx : 0 < X) (hd : 0 < d) (hj : j ≤ X) :
    mean X (fun m => test d (m+j)) ≤ 2*(1/(d:ℝ)) := by
  have hb := test_le hd (j+X)
  rw [mean,div_le_iff₀ (by positivity),sum_range_add] at hb
  have hn : 0 ≤ ∑ m ∈ range j, test d m :=
    sum_nonneg fun m _ => by unfold test;split <;> norm_num
  have he (m) : test d (m+j) = test d (j+m) := by rw [Nat.add_comm]
  simp only [mean,he,div_le_iff₀ (by positivity : 0 < (X:ℝ))]
  have hle := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hj : (j:ℝ) ≤ X)
    (show 0 ≤ (1:ℝ)/d by positivity)
  rw [Nat.cast_add] at hb
  linarith

def penaltyAt (g : Finset ℕ) (j m : ℕ) := ∑ d ∈ g, test d (m+j)
lemma penaltyAt_nn (g : Finset ℕ) (j m : ℕ) : 0 ≤ penaltyAt g j m :=
  sum_nonneg fun _ _ => by unfold test;split <;> norm_num

namespace Law
variable {ι G : Type} [Fintype ι] [AddCommGroup G]
  (l : Law ι G) {s t g : Finset ℕ} {X P : ℕ}

def safeAt (g : Finset ℕ) (m : ℕ) := ∀ i, ∀ d ∈ g, ¬d ∣ m+1+l.off i

theorem affected [Fintype G] (hg : Positive g) (hx : 0 < X) (ht : l.top ≤ X)
    (h : ∀ m, l.safeAt g m → l.vector t m = l.vector s m) (χ : AddChar G ℂ) :
    ‖avg X (l.coeff χ t) - avg X (l.coeff χ s)‖ ≤
      4*Fintype.card ι*mass g := by
  rw [avg_sub]
  apply (avg_bound _ _).trans
  let f (i : ι) := penaltyAt g (l.off i)
  apply le_trans (b := mean X (fun m => 2 * ∑ i, f i m))
  · apply mean_mono
    intro m _
    have hn (i) (_ : i ∈ univ) : 0 ≤ f i m := penaltyAt_nn _ _ _
    by_cases hm : l.safeAt g m
    · simp only [coeff,h m hm,sub_self,norm_zero]
      exact mul_nonneg (by norm_num) (sum_nonneg hn)
    unfold safeAt at hm
    push Not at hm
    obtain ⟨i,d,hd,he⟩ := hm
    have h1 : 1 ≤ f i m := by
      have ht' : test d (m+l.off i) = 1 :=
        ite_eq_left (show d ∣ m+l.off i+1 by rw [show m+l.off i+1 = m+1+l.off i by omega]; exact he)
      exact ht'.symm.le.trans (single_le_sum (f := fun d => test d (m+l.off i))
        (fun _ _ => by unfold test;split <;> norm_num) hd)
    have h2 := h1.trans (single_le_sum hn (mem_univ i))
    apply (norm_sub_le _ _).trans
    rw [l.coeff_norm,l.coeff_norm]; linarith
  have hi (i) : mean X (f i) ≤ 2*mass g := by
    unfold f penaltyAt
    rw [mean_sum g X (fun d m => test d (m+l.off i)),mass,mul_sum]
    exact sum_le_sum fun _ hd => shift_test hx (hg _ hd) ((l.bound i).trans ht)
  rw [mean_scale,mean_sum univ X f]
  have h0 := sum_le_sum (s := univ) (fun i _ => hi i)
  rw [sum_const,card_univ,nsmul_eq_mul] at h0
  linarith

lemma drop_block (hd : Disjoint s t) (hp : ∀ d ∈ t, P ∣ d) (m : ℕ)
    (hn : ∀ i, ¬P ∣ m+1+l.off i) : l.vector (s ∪ t) m = l.vector s m := by
  rw [l.vector_union hd,sum_eq_zero (fun d h => ?_),add_zero]
  exact sum_eq_zero fun i _ => ite_eq_right fun e => hn i (dvd_trans (hp _ h) e)

end Law

end Carries
