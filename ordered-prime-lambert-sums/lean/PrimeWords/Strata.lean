module

public import PrimeWords.Moments

@[expose] public section
noncomputable section
namespace PrimeWords
open Finset

namespace Screen
open CoprimeSums.Sieve
variable {w v : Weight} {r s E F : ℝ} {S T : Finset ℕ} {B : ℕ → Finset ℕ}


variable {h k s W : ℕ} {P : ℕ → Finset ℕ}

theorem Zmono : Monotone Z :=
  fun _ _ ht => Nat.pow_le_pow_right (by decide) (Nat.pow_le_pow_right (by decide) ht)

def index (s h p : ℕ) := (Icc 1 h).filter fun k => 2*s*k ≤ p ∧ p ≤ Z (h-k)
def banned (s h : ℕ) (P : ℕ → Finset ℕ) (p : ℕ) := (index s h p).biUnion P

theorem index_limit {p : ℕ} (lim : ∀ k : ℕ, k ∈ index s h p → k ≤ W)
    (size : ∀ k, 0 < k → #(P k) ≤ s) : #(banned s h P p) ≤ s*W := by
  have sub : index s h p ⊆ Icc 1 W :=
    fun k hk => mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hk).1).1,lim k hk⟩
  have ht := card_le_card sub
  rw [Nat.card_Icc] at ht
  refine (card_biUnion_le_card_mul _ _ s
    (fun k hk => size k (mem_Icc.mp (sub hk)).1)).trans ?_
  rw [mul_comm s W]
  exact Nat.mul_le_mul_right _ (by omega)

theorem screened (W h : ℕ) (hs : 1 ≤ s) (size : ∀ k, 0 < k → #(P k) ≤ s) :
    Plan (avoid (banned s h P)) (sites h W) (span s h) := by
  apply avoid_plan hs
  · intro p _
    have hu : ∀ k, k ∈ index s h p → k ≤ p/(2*s) := by
      intro k hk
      apply (Nat.le_div_iff_mul_le (by omega)).mpr
      rw [mul_comm]
      exact (mem_filter.mp hk).2.1
    refine (Nat.mul_le_mul_left _ (index_limit hu size)).trans ?_
    rw [← mul_assoc]
    exact Nat.mul_div_le _ _
  intro p _ t _ hp
  refine index_limit (fun k hk => ?_) size
  have hq := (mem_filter.mp hk).2.2
  have ht : t < h-k := lt_of_not_ge (fun hle => (hp.trans_le (hq.trans (Zmono hle))).false)
  omega

def options (W X s h k : ℕ) := (Icc 2 ((2*X^2)^2)).filter fun p =>
  p.Prime ∧ ¬p ∣ W ∧ (p ≤ 2*s*k ∨ Z (h-k) < p)

theorem precluded {a t x p : ℕ}
    (ht : t ∈ Pool (avoid (banned s h P)) (sites h W) (span s h) W a)
    (hk : 0 < k) (hx : x ∈ P k) (hp : p ∈ outside W (t+x)) (hs : 1 ≤ s) :
    p ≤ 2*s*k ∨ Z (h-k) < p := by
  obtain ⟨hd,hw⟩ := mem_filter.mp hp
  obtain ⟨pr,hp',_⟩ := Nat.mem_primeFactors.mp hd
  by_contra! h'
  have hl : 2 < p := lt_of_le_of_lt (by nlinarith) h'.1
  have hj : k ≤ h := by
    by_contra! e
    have := h'.2
    rw [Nat.sub_eq_zero_of_le e.le,show Z 0 = 2 by rfl] at this
    omega
  have he := (site_iff (h:=h)).mpr
    ⟨⟨hl,h'.2.trans (Zmono (Nat.sub_le _ _))⟩,pr,hw⟩
  exact good_shift (mem_filter.mp ht).2.2 he
    (mem_biUnion.mpr ⟨k,mem_filter.mpr ⟨mem_Icc.mpr ⟨hk,hj⟩,h'.1.le,h'.2⟩,hx⟩) hp'

theorem options_cover {a t x : ℕ}
    (ht : t ∈ Pool (avoid (banned s h P)) (sites h W) (span s h) W a)
    (hk : 0 < k) (hx : x ∈ P k) (hs : 1 ≤ s)
    (hu : t+x ≤ (2*(span s h)^2)^2) :
    outside W (t+x) ⊆ options W (span s h) s h k := by
  intro p hp
  obtain ⟨he,hn⟩ := mem_filter.mp hp
  obtain ⟨pr,hd,hh⟩ := Nat.mem_primeFactors.mp he
  exact mem_filter.mpr ⟨mem_Icc.mpr ⟨pr.two_le,(Nat.le_of_dvd (Nat.pos_of_ne_zero hh) hd).trans hu⟩,
    pr,hn,precluded ht hk hx hp hs⟩


end Screen

end PrimeWords
