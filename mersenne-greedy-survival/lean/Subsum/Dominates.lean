module
public import Subsum.Forest

@[expose] public section

noncomputable section
namespace Subsum
open Finset

variable {N Y Z m v i p q d e r s t : ℕ} {a x : ℝ} {l b : List ℕ}

def price (a x : ℝ) (Y Z s : ℕ) (l : List ℕ) :=
  W a l.prod * W 2 (mid Y Z l) * x^s

theorem Segment.price_bound (h : Segment m Y Z v s t p q d i e r l b)
    (ha : 0 ≤ a) (hx : 0 ≤ x) (hx' : x ≤ 1) :
    price a x Y Z s l ≤ W a p * (W 2 q * (x^e * (W a d * price a x Y Z r b))) := by
  unfold price
  have hw := W_le h.pos ha
  have hx'' := pow_le_pow_of_le_one hx hx' h.delay
  rw [h.prod,h.medium,W_mul,W_mul,W_mul,W_mul 2]
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (W_nn ..) hw) (W_nn ..)) (W_nn ..)) (mul_nonneg (W_nn ..) (W_nn ..)))
    hx'' (pow_nonneg hx s) ?_) ?_
  · exact mul_nonneg (mul_nonneg (mul_nonneg (W_nn ..) (W_nn ..)) (W_nn ..))
      (mul_nonneg (W_nn ..) (W_nn ..))
  · rw [pow_add]; exact le_of_eq (by ring)

theorem forest_dominates (ha : 0 ≤ a) (hx : 0 ≤ x) (hx' : x ≤ 1) (hZ : 1 ≤ Z)
    (h : Route m v s t l) (hv : m < v) (hs : 2*s ≤ m) (hn : v ≤ N)
    {k : ℕ} (hk : l.length < k) :
    price a x Y Z s l ≤ forest N Y Z a x k v t := by
  induction k generalizing v s l with
  | zero => omega
  | succ k ih =>
    obtain ⟨p,q,d,i,e,r,b,H⟩ := segment (Y:=Y) (Z:=Z) h hv
    obtain ⟨hp,hq,hd,hi⟩ := H.parts hs hn (h.small hv (by omega)) (h.back.bounds hv).2 hZ
    have hr := H.delay
    refine (H.price_bound ha hx hx').trans (le_trans ?_ (forest_min hx a hp hq
      (show e ≤ N by omega) Z k v t))
    apply mul_le_mul_of_nonneg_left _ (W_nn ..)
    apply mul_le_mul_of_nonneg_left _ (W_nn ..)
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg hx _)
    have hf := forest_nn hx N Y Z a k
    unfold branch
    rcases H.kind with ⟨rfl,rfl,rfl⟩|⟨hd',hl⟩
    · refine le_add_of_le_of_nonneg (le_trans ?_ (pull_min ctrl_diag.nn hi H.loc
        (H.bound hs) _)) (blend_nn (W_nn a) (fun d => pull_nn hf N (p*q) d e) _ _)
      simpa [price,mid,diag] using pow_le_one₀ hx hx' (n:=r)
    · refine le_add_of_nonneg_of_le (pull_nn ctrl_diag.nn ..)
        (le_trans ?_ (lower_blend (fun d _ => W_nn a d)
          (fun d _ => pull_nn hf N (p*q) d e) (mem_Ioc.mpr ⟨hd',hd⟩) v t))
      apply mul_le_mul_of_nonneg_left _ (W_nn ..)
      exact (ih H.rest H.high (by omega) (mem_Icc.mp hi).2 (by omega)).trans
        (pull_min hf hi H.loc (H.bound hs) t)

end Subsum
