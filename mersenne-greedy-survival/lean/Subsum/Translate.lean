module
public import Subsum.Projection

@[expose] public section

noncomputable section
namespace Subsum
open Finset

open scoped Classical
variable {W m N L n h J q X D R : ℕ} {P : ℝ} {V : Finset ℕ}

def Clean (m L N J q : ℕ) :=
  ∀ y ≤ N, #(sites m L N y) ≤ J → separate (box (coords m L N y) (band m)) q

theorem grid_signal (hw : N+L < W) (hr : Ready W m L N J 1 h) (hm : 4 ≤ m)
    (hc : Clean m L N J q) (hj : J+1 ≤ m) (hn : 2*n ≤ N) (hq : 0 < q)
    (hv : ∀ a ∈ V, Signal m n (frac q a-P)) :
    (#V:ℝ) ≤ 1024*q*u m*u (12*h) := by
  rcases V.eq_empty_or_nonempty with ht|⟨a,ha⟩
  · rw [ht,card_empty,Nat.cast_zero]; have := up m; have := up (12*h); positivity
  have hmn := (hv a ha).lt
  obtain ⟨S,hS⟩ := hr.pack n hmn hn
  obtain ⟨y,rfl⟩ := card_eq_one.mp hS.card
  have hy := hS.good y (mem_singleton_self _)
  have hb := hy.high
  have hc' := hc y (by omega) hy.size
  have hs : #(coords m L N y) ≤ m :=
    (card_insert_le _ _).trans ((Nat.succ_le_succ hy.size).trans hj)
  have he (A : Finset ℕ) : ∃ j, Matches W m L N y q A j :=
    match_grid hm hs (mem_insert_self _ _) hq hc' _
  choose j hj' using he
  let U := V ×ˢ words W
  let t (p : ℕ × Finset ℕ) : ℤ := p.1 - j p.2
  let T := U.image t
  have hx (p) (hp : p ∈ U) :
      p.2 ∈ alerts W m L N q y P (t p) ∧ |(t p:ℝ)-P*q| ≤ 3*q :=
    match_marked hw hr hn hS hq (hv _ (mem_product.mp hp).1) (mem_product.mp hp).2 (hj' _)
  have ht : (#T:ℝ) ≤ 7*q := by
    have : (1:ℝ) ≤ q := by exact_mod_cast hq
    refine (nearby_integers (c:=P*q) (r:=3*q) (by positivity) ?_).trans (by linarith)
    intro k hk
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hk
    exact (hx p hp).2
  let r := 11*u m*u (12*h)*2^W
  have hl (k : ℤ) : (#(alerts W m L N q y P k):ℝ) ≤ r := by
    have h := hr.bound hmn hn hS (phaseGrid q L P k) (fun _ => false) (P-k/q)
    rw [mul_one,u,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)] at h
    exact h
  have hp : (#U:ℝ) ≤ #T*r := by
    apply union_cost (fun k p => belongs (t p) k) (fun p h => ⟨t p,mem_image_of_mem t h,rfl⟩)
    intro k _
    refine (Nat.cast_le.mpr (card_le_card_of_injOn Prod.snd ?_ ?_)).trans (hl k)
    · intro p h
      have heq : t p = k := (mem_filter.mp h).2
      rw [← heq]
      exact (hx p (mem_filter.mp h).1).1
    · intro p h b g eq
      have heq : t p = k := (mem_filter.mp h).2
      have heq' : t b = k := (mem_filter.mp g).2
      unfold t at heq heq'
      rw [eq] at heq
      exact Prod.ext (by omega) eq
  unfold U at hp
  rw [card_product,words_card,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at hp
  have := up m
  have := up (12*h)
  have hc'' := hp.trans (mul_le_mul_of_nonneg_right ht (show 0 ≤ r by unfold r; positivity))
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < 2^W)
  refine hc''.trans ?_
  unfold r
  rw [← mul_assoc,← mul_assoc,← mul_assoc]
  rw [mul_right_comm 7]
  gcongr
  norm_num

theorem clean_leak (g : Layout D m N R 1 h) (hx : 2*X ≤ N) (hq : 0 < q)
    (hc : Clean m (120*h) N (R^3) q) : Leak q X m h := by
  have hh := g.lim₂
  have hr := g.big
  have hj : R^3+1 ≤ m := by
    have := Nat.pow_lt_pow_right (by omega : 1 < R) (by decide : 3 < 10)
    omega
  have hd := g.depth
  have ht := g.ready (by omega : D ≤ N+120*h+1)
  intro P V hv
  simpa using union_cost (T:=Icc 1 X) (S:=V) (fun n a => Signal m n (frac q a-P))
    (fun a ha => (hv a ha).2.signal) (fun _ hn =>
      grid_signal (by omega) ht (by omega) hc hj (by have := (mem_Icc.mp hn).2; omega) hq
        (fun _ ha => (mem_filter.mp ha).2))

end Subsum
