module
public import NormalLambert.Sampling

@[expose] public section
namespace NormalLambert
open Finset Filter MeasureTheory
open scoped Classical Topology
noncomputable section

variable {b k s o p q i : ℕ} {x y : ℝ} {a c v w : Row} {f g h : Sample}

def contrast (b i j : ℕ) : ℝ := (if j%b = i then 1 else 0) - 1/b

lemma contrast_bound (hb : 2 ≤ b) (i : ℕ) : Bounded 1 (contrast b i) := by
  have hb' := one_lt' hb
  have h0 : (0:ℝ) ≤ 1/b := by positivity
  have h1 : (1:ℝ)/b ≤ 1 := (div_le_one (by positivity)).mpr hb'.le
  intro j
  rw [abs_le,contrast]
  split <;> constructor <;> linarith

lemma contrast_zero (hi : i < b) : Centred b (contrast b i) := by
  have hp : ∀ u v, u ≡ v [MOD b] → contrast b i u = contrast b i v := by
    intro u v h
    unfold contrast
    rw [show u % b = v % b from h]
  refine ⟨hp,?_⟩
  intro u
  induction u with
  | zero =>
    have he : (∑ j ∈ range b, (if j%b = i then (1:ℝ) else 0)) = 1 := by
      rw [sum_congr rfl (g:=fun j => if j = i then (1:ℝ) else 0)
        (fun j hj => by rw [Nat.mod_eq_of_lt (mem_range.mp hj)])]
      simp [hi]
    simp only [zero_add,contrast,sum_sub_distrib,he,sum_const,card_range,nsmul_eq_mul]
    have hb : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
    field_simp
    ring
  | succ u ih =>
    let F := fun j => contrast b i (u+j)
    have ht := sum_range_succ F b
    rw [sum_range_succ' F] at ht
    have he : F b = F 0 := hp _ _ (by simp [Nat.ModEq])
    rw [he,add_right_cancel_iff] at ht
    rw [show (∑ j ∈ range b, contrast b i (u+1+j)) = ∑ j ∈ range b, F (j+1) from
      sum_congr rfl fun j _ => by unfold F;rw [show u+1+j=u+(j+1) by omega],ht]
    exact ih

def Matches (s p : ℕ) (v d : Row) (n : ℕ) : Prop :=
  ∀ j < s, p ≤ j → d (n+1+j) = v j

def suffix (s p q : ℕ) (v w : Row) : Sample :=
  fun a c n => if Matches s p v a n ∧ Matches s q w c n then 1 else 0

lemma suffix_tail (s p q : ℕ) (v w : Row) : TailTest s p q (suffix s p q v w) := by
  constructor
  · intro a c n
    unfold suffix
    split <;> simp
  intro a c d e n hd he
  have heq {p : ℕ} {a b : Row} (h : ∀ j < s, p ≤ j → a (n+1+j) = b (n+1+j)) (u : Row) :
      Matches s p u a n ↔ Matches s p u b n := by
    unfold Matches
    exact forall_congr' fun j => forall_congr' fun hj => forall_congr' fun hp => by rw [h j hj hp]
  simp only [suffix,heq hd v,heq he w]

lemma matches_step (ho : o < s) (n : ℕ) :
    Matches s o v a n ↔ a (n+1+o) = v o ∧ Matches s (o+1) v a n := by
  exact ⟨fun h => ⟨h o ho le_rfl,fun j hj hl => h j hj (by omega)⟩,
    fun h j hj hl => by rcases hl.eq_or_lt with rfl | h';exact h.1;exact h.2 j hj h'⟩

def Frequency (b k : ℕ) (x : ℝ) (f : Sample) (y : ℝ) :=
  ∀ᵐ z ∂critical b k, ∀ d c, AtCode b k x z d c →
    Tendsto (fun N : ℕ => (∑ n ∈ range N, f d c n)/N) atTop (𝓝 y)

lemma Frequency.add (hf : Frequency b k x f y) (hg : Vanishes b k x g) (r : ℝ)
    (he : ∀ a c, Digits b a → Digits k c → ∀ n, h a c n = g a c n + r * f a c n) :
    Frequency b k x h (r*y) := by
  unfold Frequency
  filter_upwards [hf,hg] with z ht hu d c hv
  have hl := (hu d c hv).add ((ht d c hv).const_mul r)
  rw [zero_add] at hl
  refine hl.congr' (Eventually.of_forall fun N => ?_)
  simp only [he d c hv.1 hv.2.1,sum_add_distrib,← mul_sum,add_div,mul_div_assoc]

lemma free_frequency (hb : 2 ≤ b) (hk : 2 ≤ k) (s : ℕ) (v w : Row) (hw : ∀ j < s, w j < k)
    (x : ℝ) (o : ℕ) (ho : o ≤ s) :
    Frequency b k x (suffix s s o v w) ((1/(k:ℝ))^(s-o)) := by
  induction ho using Nat.decreasingInduction with
  | self =>
    apply Eventually.of_forall
    intro z _ _ _
    rw [Nat.sub_self,pow_zero]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with N hn
    have hm (v d : Row) (n : ℕ) : Matches s s v d n := fun _ h h' => False.elim (h.not_ge h')
    simp [suffix,hm, show (N:ℝ) ≠ 0 by positivity]
  | of_succ j hj ih =>
    have hv := free_vanishes hb hk hj (suffix_tail s s (j+1) v w)
      (contrast_zero (hw j hj)) (contrast_bound hk _) x
    rw [show s-j=s-(j+1)+1 by omega,pow_succ']
    apply ih.add hv
    intro a c _ hc n
    simp only [freeTest,suffix,matches_step (v:=w) (o:=j) hj,contrast,Nat.mod_eq_of_lt (hc.2 _)]
    split_ifs <;> first | ring1 | grind

lemma joint_frequency (hb : 2 ≤ b) (hk : 2 ≤ k) (s : ℕ) (v w : Row)
    (hv : ∀ j < s, v j < b) (hw : ∀ j < s, w j < k) (x : ℝ) (o : ℕ) (ho : o ≤ s) :
    Frequency b k x (suffix s o 0 v w) ((1/(b:ℝ))^(s-o)*(1/(k:ℝ))^s) := by
  induction ho using Nat.decreasingInduction with
  | self =>
    rw [Nat.sub_self,pow_zero,one_mul]
    exact free_frequency hb hk s v w hw x 0 (by omega)
  | of_succ j hj ih =>
    have hu := forced_vanishes hb hk hj (suffix_tail s (j+1) 0 v w)
      (contrast_zero (hv j hj)) (contrast_bound hb _) x
    rw [show s-j=s-(j+1)+1 by omega,pow_succ',mul_assoc]
    apply ih.add hu
    intro a c ha _ n
    simp only [forced,suffix,matches_step (v:=v) (o:=j) hj,contrast,Nat.mod_eq_of_lt (ha.2 _)]
    split_ifs <;> first | ring1 | grind

end
end NormalLambert
