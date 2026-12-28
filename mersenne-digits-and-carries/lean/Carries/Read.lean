module
public import Carries.Stream
public import Carries.Pool
public import Carries.Target

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open scoped Classical
variable {K P X m : ℕ} {y r : ℝ}

def residue (X : ℕ) := (6*(X:ℝ)+4)*q X
def distNext (P m : ℕ) := P-m%P

theorem plus_err (y r z : ℝ) (m : ℕ) :
    err (y+z) r m ≤ err y r m + charge z m := by
  rw [err,add_sub_right_comm,mul_add]
  exact Int.fract_add_le _ _

theorem read_err {s : Finset ℕ} (hs : ∀ d ∈ s, 0 < d) (hm : m ≤ X) (y r : ℝ) :
    err (y+value s) r m ≤ err (y+truncVal (sums s) (3*X)) r m + residue X := by
  rw [read_values s hs (3*X),← add_assoc]
  apply (plus_err _ _ _ _).trans
  have hn := sum_nonneg (s := s) (fun d hd => (rest_bounds (hs d hd) (3*X)).1)
  exact add_le_add le_rfl ((fract_le (mul_nonneg (by positivity) hn)).trans
    (shifted_rest s hs hm))

namespace Pool.Groups
variable (a : Groups K)

def baseline (P : ℕ) := stream P (fun v => base (a.hits (v+1)))

theorem streams (ha : a.Primes) (hp : 0 < P) (N : ℕ) :
    truncVal (sums (a.block P)) N =
    truncVal (stream P a.w) N + truncVal (a.baseline P) N := by
  rw [truncVal,truncVal,truncVal,← sum_add_distrib]
  refine sum_congr rfl (fun i _ => ?_)
  rw [← mul_add,baseline,stream,stream,sums]
  by_cases hd : P ∣ i+1
  · have hv : i+1 = P*(i/P+1) := by
      obtain ⟨v,hv⟩ := hd
      cases v with
      | zero => simp at hv
      | succ v =>
        have he : i = (v+1)*P-1 := by rw [mul_comm]; omega
        rw [he,at_next hp,← he,hv]
    rw [ite_eq_left hd,ite_eq_left hd,hv,a.block_count ha hp,add_comm (base _),w]
  rw [ite_eq_right hd,ite_eq_right hd,add_zero,atPos]
  rw [sum_eq_zero (fun d h => ite_eq_right (fun he =>
    hd (dvd_trans (a.support ha h).1 he)))]

theorem base_cost (hp : 0 < P) (X : ℕ) :
    mean X (charge (truncVal (a.baseline P) (3*X))) ≤ 3/P := by
  apply dyadic_mean hp
  intro i
  unfold baseline stream base
  split
  · rename_i hd
    dsimp only
    split
    · exact Or.inl rfl
    exact Or.inr ⟨hd,_,rfl⟩
  exact Or.inl rfl

theorem read_block (ha : a.Primes) (hp : 0 < P) (hk : (K:ℝ) ≤ 2^P)
    (hx : P ≤ 2*X) (hm : m < X) (y r : ℝ) :
    err (y+value (a.block P)) r m ≤
      Int.fract (2^m*(y-r)+q (distNext P m)*a.w (m/P)) +
      2*q (distNext P m) + charge (truncVal (a.baseline P) (3*X)) m + residue X := by
  have hu := Nat.mod_lt m hp
  have ht : (m/P+1)*P = m+distNext P m := by
    rw [Nat.succ_mul, distNext]
    have := Nat.div_add_mod m P
    rw [Nat.mul_comm P] at this
    omega
  apply (read_err (fun d h => hp.trans_le (a.support ha h).2.1) hm.le y r).trans
  rw [a.streams ha hp, ← add_assoc]
  refine add_le_add ((plus_err _ _ _ _).trans (add_le_add ?_ le_rfl)) le_rfl
  rw [err,add_sub_right_comm,mul_add]
  exact stream_cost (fun v => ⟨a.w_nn v,(a.w_le v).trans hk⟩) a.w_nat ht
    (by unfold distNext; omega) (by unfold distNext; omega) (by unfold distNext; omega) _

theorem first_full {C : ℕ} (a : Groups (C+1)) (hr : Rot (r-y) P)
    (hc : (C:ℝ) = (2^P-1)*Int.fract (r-y)) (hp : 0 < P) (m : ℕ)
    (h : a.w (m/P) = (↑(C+1:ℕ):ℝ)) :
    Int.fract (2^m*(y-r)+q (distNext P m)*a.w (m/P)) ≤ q (distNext P m) := by
  have he := hr.plus hc (m/P) (m%P) (Nat.mod_lt m hp)
  rw [Nat.mul_comm (m/P),Nat.div_add_mod] at he
  rw [h,Nat.cast_add,Nat.cast_one,distNext,he]
  exact mul_le_of_le_one_right (q_pos _).le (sub_le_self _ (Int.fract_nonneg _))

end Pool.Groups

end Carries
