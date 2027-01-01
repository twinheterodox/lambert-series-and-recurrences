module
public import NormalLambert.Parameters

@[expose] public section
namespace NormalLambert
open Finset
open scoped Classical
noncomputable section

variable {b k T L Y s o n u r a M m : ℕ} {x : ℝ} {c d p : Row}

lemma predict_congr (hm : L ≤ m) (he : ∀ i ≤ M, c i = d i) (hn : n+L ≤ M) :
    predict b m L x p c n = predict b m L x p d n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n ≤ m
    · rw [predict_start h,predict_start h]
    rw [predict_next hm (by omega),predict_next hm (by omega)]
    congr 2
    apply sum_congr rfl
    intro j hj
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    unfold coeff
    rw [he _ (by omega)]
    congr 3
    apply sum_congr rfl
    intro i hi
    have hi' := before (by omega : L < n) hj' hi
    rw [joinRow,joinRow,he _ (by omega),ih i hi' (by omega)]

abbrev Sample := Row → Row → ℕ → ℝ
def trial (b m L : ℕ) (x : ℝ) (P : Row → Row) (f : Sample) (n : ℕ) (c : Row) :=
  f (predict b m L x (P c) c) c n

def Initial (m : ℕ) (P : Row → Row) :=
  ∀ c d, (∀ i ≤ m, c i = d i) → P c = P d

structure LocalTest (s : ℕ) (f : Sample) : Prop where
  bound : ∀ a c n, |f a c n| ≤ 1
  agree : ∀ a c d e n, (∀ j < s, a (n+1+j) = d (n+1+j) ∧ c (n+1+j) = e (n+1+j)) →
    f a c n = f d e n

def neighborhood (T u : ℕ) :=
  (Icc 1 (4*T^2)).biUnion fun r => Icc (r*u-(8*T^3+T)) (r*u)

lemma neighborhood_size (ht : 1 ≤ T) (u : ℕ) : (neighborhood T u).card ≤ 40*T^5 := by
  apply card_biUnion_le.trans
  refine (sum_le_sum (g:=fun _ => 10*T^3) fun r _ => ?_).trans ?_
  · rw [Nat.card_Icc]
    have := Nat.le_self_pow (by decide : 3 ≠ 0) T
    omega
  rw [sum_const,smul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
  exact le_of_eq (by ring)

lemma Scale.nearby (h : Scale T L Y s o) (hn : n < T^8) (hu : T^6 < u)
    {j : ℕ} (hj : j < s) (hg : Trace L u (n+1+j)) : n ∈ neighborhood T u := by
  obtain ⟨r,hr,hl,hh⟩ := hg
  obtain ⟨_,hlt,hst,_,h6,h7,h8,h4,_⟩ := h.facts
  have ht := h.big
  have hr' : r ≤ 4*T^2 := by
    apply le_of_mul_le_mul_right _ (by positivity : 0 < T^6)
    have hx : T^6 + 4*L ≤ 2*u := by omega
    have hx' := Nat.mul_le_mul_left r hx
    have hne : n+1+j ≤ 2*T^8 := by omega
    nlinarith only [hh,hx',hne,Nat.zero_le L]
  have hy := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hr') hlt
  have hy' : 2*r*L ≤ 8*T^3 := hy.trans_eq (by ring)
  exact mem_biUnion.mpr ⟨r,mem_Icc.mpr ⟨hr,hr'⟩,mem_Icc.mpr (by omega)⟩

variable {f : Sample} {P : Row → Row}
lemma Scale.affected_bound (h : Scale T L Y s o) (hu : T^6 < u)
    (hf : LocalTest s f) (hP : Initial (T^6) P) (b a : ℕ) (x : ℝ) :
    (affected (eligible Y T a o) (trial b (T^6) L x P f) u).card ≤ 40*T^5 := by
  apply le_trans _ (neighborhood_size (by have := h.big;omega) u)
  apply card_le_card
  intro n hn
  obtain ⟨he,hn⟩ := mem_filter.mp hn
  have hn' := mem_range.mp (mem_filter.mp he).1
  by_contra hn''
  apply hn
  intro c d hcd
  have heq := hP c d (fun i hi => hcd i (by omega))
  unfold trial
  rw [heq]
  apply hf.agree
  intro j hj
  have hg : ¬ Trace L u (n+1+j) := fun hg => hn'' (h.nearby hn' hu hj hg)
  have hm : L ≤ T^6 := by have := h.facts;omega
  exact ⟨by_contra fun e => hg (influence hm hcd e),
    hcd _ (fun eq => hg (eq ▸ direct (j:=0) (by omega)))⟩

end
end NormalLambert
