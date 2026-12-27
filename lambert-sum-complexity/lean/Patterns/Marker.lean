module
public import Patterns.ChoosePoint

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

namespace Signal
open E257 Sieve Real
open scoped Classical
variable {A : Set ℕ} {a b n t D Z k P H L K : ℕ}
open CRT Prism
variable {s l M W₀ r₀ X j y Q r : ℕ}
variable {B : Bundle K H s l M Z W₀ r₀ (s/2)} {σ : B.Idx → Bool}
variable {g : Game A a t L X B σ} {z : ℕ} {T : ℝ}

structure Depth (b K P r L V : ℕ) : Prop where
  base : 2 ≤ b
  low : K < L
  gap : P < r
  room : 8*r ≤ K
  lower : b^(4*r)*V ≤ b^L
  upper : b^L ≤ b^(5*r)*V

theorem depth_exists (hb : 2 ≤ b) (ha : 0 < a) (hr : a*a ≤ r) (hp : P < r)
    (hk : 8*r ≤ K) {V : ℕ} (hV : b^(2*K) < V) :
    ∃ L d : ℕ, L+1 = a*(1+a*d) ∧ Depth b K P r L V := by
  have h1 : 1 < b := hb
  have h2 : 0 < a*a := Nat.mul_pos ha ha
  have h3 := Nat.le_mul_of_pos_left a ha
  let n := Nat.log b V
  have hv : 0 < V := Nat.zero_le _ |>.trans_lt hV
  have hm : V < b^(n+1) := Nat.lt_pow_succ_log_self h1 V
  have hn : 2*K < n+1 := (pow_lt_pow_iff_right₀ h1).mp (hV.trans hm)
  let x := n+4*r+1+1-a
  let d := (x+(a*a-1))/(a*a)
  have h4 : x ≤ a*a*d ∧ a*a*d ≤ x+(a*a-1) := by
    have e := Nat.mod_add_div (x+(a*a-1)) (a*a)
    have f := Nat.mod_lt (x+(a*a-1)) h2
    unfold d; omega
  let L := a + a*a*d - 1
  have h5 : n+1+4*r ≤ L ∧ L ≤ n+5*r := by unfold L; unfold x at h4; omega
  refine ⟨L,d,by rw [mul_add,mul_one,← mul_assoc]; unfold L; omega,
    hb,by omega,hp,hk,?_,?_⟩
  · refine (Nat.mul_le_mul_left _ hm.le).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ h1.le (by omega)
  · refine le_trans ?_ (Nat.mul_le_mul_left _ (Nat.pow_log_le_self b hv.ne'))
    rw [← pow_add]
    exact pow_le_pow_right₀ h1.le (by change L ≤ 5*r+n; omega)

namespace Depth
variable {V : ℕ} (e : Depth b K P r L V)
include e

theorem size {w : ℕ} (hw : V ≤ w) (hw' : w ≤ 2^(P+1)*V) :
    (b:ℝ)^(K-5*r) ≤ w*(1/(b:ℝ))^(L-K) ∧
    (w:ℝ)*(1/(b:ℝ))^(L-K) ≤ (b:ℝ)^(K-3*r) := by
  have hb := e.base
  have hl := e.low
  have hk := e.room
  have hp := e.gap
  have hb' : 0 < (b:ℝ) := by positivity
  rw [one_div,inv_pow,← div_eq_mul_inv,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity),
    ← pow_add,← pow_add]
  constructor
  · have h : b^(K-5*r+(L-K)) ≤ w := by
      apply le_trans _ hw
      apply Nat.le_of_mul_le_mul_left _ (show 0 < b^(5*r) by positivity)
      rw [← pow_add,show 5*r+(K-5*r+(L-K)) = L by omega]
      exact e.upper
    exact_mod_cast h
  · have h : w ≤ b^(K-3*r+(L-K)) := by
      refine hw'.trans <| le_trans (Nat.mul_le_mul_right _ (show 2^(P+1) ≤ b^r by
        exact (Nat.pow_le_pow_left hb _).trans (Nat.pow_le_pow_right (by omega) hp))) ?_
      apply Nat.le_of_mul_le_mul_left _ (show 0 < b^(4*r) by positivity)
      rw [← mul_assoc,← pow_add,← pow_add,show 4*r+(K-3*r+(L-K)) = r+L by omega,
        show 4*r+r = r+4*r by omega,pow_add b r (4*r),pow_add b r L,mul_assoc]
      exact Nat.mul_le_mul_left _ e.lower
    exact_mod_cast h

theorem above : (2:ℝ)^P < (b:ℝ)^(K-5*r) := by
  have h : (2:ℝ) ≤ b := by exact_mod_cast e.base
  exact (pow_le_pow_left₀ (by norm_num) h _).trans_lt
    (pow_lt_pow_right₀ (by linarith) (by have := e.gap; have := e.room; omega))

theorem below {v q : ℝ} (hq : 0 < q) (hq' : q ≤ (b:ℝ)^r)
    (hv : v ≤ 2^P + (b:ℝ)^(K-3*r)) : q*v < (b:ℝ)^K := by
  have h : (2:ℝ) ≤ b := by exact_mod_cast e.base
  have hp := e.gap
  have hk := e.room
  have ht := e.above.trans_le (pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ b)
    (by omega : K-5*r ≤ K-3*r))
  have he : v < (b:ℝ)^(1+(K-3*r)) := by
    rw [pow_add,pow_one]; nlinarith [show (0:ℝ) ≤ (b:ℝ)^(K-3*r) by positivity]
  refine (mul_lt_mul_of_pos_left he hq).trans_le ?_
  refine (mul_le_mul_of_nonneg_right hq' (by positivity)).trans ?_
  rw [← pow_add]
  exact pow_le_pow_right₀ (by linarith) (by omega)

end Depth
end Signal

end Patterns
