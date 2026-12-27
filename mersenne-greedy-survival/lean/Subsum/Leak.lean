module
public import Subsum.Counts

@[expose] public section

noncomputable section
namespace Subsum
open Finset

open scoped Classical
variable {D m N R H h X q : ℕ} {A : Finset ℕ}

def Leak (q X m h : ℕ) :=
  ∀ P : ℝ, ∀ V : Finset ℕ, (∀ a ∈ V, a.Coprime q ∧ Miss m X (frac q a-P)) →
    (#V:ℝ) ≤ X*(1024*q*u m*u (12*h))

theorem periodic_leak (g : Layout D m N R H h) (hx : 2*X ≤ N) (s : Bool) :
    Leak (2*modulus D s) X m h := by
  intro P V hv
  have hd := g.lim₁
  have hp := (modulus_bounds (D:=D) (by omega) s).1
  have ht := odd_miss (g.ready le_rfl) hx s 0 (P:=P) (T:=V)
    (fun a ha => Nat.coprime_two_right.mp (Nat.coprime_mul_iff_right.mp (hv a ha).1).1)
    (fun a ha => by simpa [shifted,frac] using (hv a ha).2)
  have hu : (110:ℝ)*2^D ≤ 1024*↑(2*modulus D s : ℕ) := by
    have : (2:ℝ)^D ≤ ↑(2*modulus D s : ℕ) := by exact_mod_cast hp
    linarith
  have hd' : u (12*h*H) ≤ u (12*h) := anti (Nat.le_mul_of_pos_right _ g.pos)
  have := up m
  have := up (12*h*H)
  exact ht.trans (by gcongr)

theorem slice_lower (hq : 0 < q) (hd : q ≤ 2^(2*D+2)) (hD : 2048 ≤ D)
    (ha : A ∈ words m) (he : Leak q X m h) :
    u m*q.totient - 2^(D/2) - X*(1024*q*u m*u (12*h)) ≤ (#(slice q X m A):ℝ) := by
  let U := sectionGrid q (amount A) (amount A+u m)
  let V := U \ slice q X m A
  have hh : (#V:ℝ) ≤ X*(1024*q*u m*u (12*h)) := by
    refine he (amount A) V ?_
    intro a hg
    obtain ⟨ht,hn⟩ := mem_sdiff.mp hg
    obtain ⟨hl,hu,hc⟩ := (grid_mem hq (amount_nn ha)).mp ht
    have hp := prefix_inside (X:=X) ha hl.le hu
    refine ⟨hc,hp.2 (fun h => hn (mem_filter.mpr ⟨mem_filter.mpr ⟨?_,h⟩,hp.1⟩))⟩
    exact (pool_mem hq).mpr ⟨h.2 0 (Nat.zero_le _),hc⟩
  have hb := abs_le.mp (grid_count hq hd hD (amount_nn ha) (le_add_of_nonneg_right (up m).le))
  rw [add_sub_cancel_left] at hb
  have h₁ : #U ≤ #V+#(slice q X m A) := by
    unfold V
    rw [card_sdiff,inter_comm]
    have := card_le_card (inter_subset_right (s₁:=U) (s₂:=slice q X m A))
    omega
  have h₂ : (#U:ℝ) ≤ (#V:ℝ)+#(slice q X m A) := by exact_mod_cast h₁
  unfold U at h₂
  linarith

theorem total_slices (hq : 0 < q) (hd : q ≤ 2^(2*D+2)) (hD : 2048 ≤ D)
    (hm : 0 < m) (hx : m ≤ X) (he : Leak q X m h) :
    |passCount q X - q.totient| ≤
      2^m*(2^(D/2)+1) + X*(1024*q*u (12*h)) + 2*u m*q.totient := by
  have ha := sum_le_sum (s:=words m) fun _ ha => slice_upper hq hd hD hx ha
  have hb := sum_le_sum (s:=words m) fun _ ha => slice_lower hq hd hD ha he
  rw [← pass_sum _ _ m,sum_const,words_card,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat] at ha hb
  have hu : (2:ℝ)^m*u m = 1 := by simp [u]
  have ht := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (tail_bound hm) (Nat.cast_nonneg (α:=ℝ) q.totient))
    (by positivity : 0 ≤ (2:ℝ)^m)
  rw [two_mul m,uadd] at ht
  have := up (12*h)
  have := up m
  rw [abs_le]
  constructor
  · linarith [congrArg (· * (q.totient:ℝ)) hu,congrArg (· * (X*(1024*q*u (12*h)))) hu,
      show 0 ≤ u m*q.totient by positivity,show 0 ≤ (2:ℝ)^m by positivity]
  · linarith [congrArg (· * (q.totient:ℝ)) hu,congrArg (· * (u m*q.totient)) hu,
      show 0 ≤ X*(1024*q*u (12*h)) by positivity]

end Subsum
