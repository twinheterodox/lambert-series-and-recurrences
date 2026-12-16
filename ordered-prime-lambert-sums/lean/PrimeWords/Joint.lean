module

public import PrimeWords.Select

@[expose] public section
noncomputable section
namespace PrimeWords
open Finset

namespace Screen
open CoprimeSums.Sieve
variable {w v : Weight} {r s E F : ℝ} {S T : Finset ℕ} {B : ℕ → Finset ℕ}


theorem near {X t x k : ℕ} (hX : 2 ≤ X) (ht : t < X^4)
    (h : x ≤ X*(k+1)) (hk : k ≤ X^2) : t+x ≤ (2*X^2)^2 := by
  have hv : k+1 ≤ X^3 := by nlinarith [Nat.mul_le_mul_left (X^2) hX]
  have hu := h.trans (Nat.mul_le_mul_left _ hv)
  nlinarith

theorem far {X t x k W : ℕ} (hX : 2 ≤ X) (ht : t < X^4)
    (h : x ≤ X*(k+1)) (hk : X^2 < k) (hx : 0 < x) :
    #(outside W (t+x)) ≤ 2*k+2 := by
  refine factor_bound (b:=2) (by decide) (by omega) (filter_subset _ _)
    (fun p hp => (Nat.mem_primeFactors.mp (mem_filter.mp hp).1).1.two_le) ?_
  have hh : X ≤ k := by nlinarith
  have hu : t+x ≤ 4*k^2 := by nlinarith [Nat.pow_le_pow_left hk.le 2, Nat.mul_le_mul_right (k+1) hh]
  rw [pow_add, mul_comm 2 k, pow_mul]
  exact hu.trans (by nlinarith [Nat.pow_le_pow_left (Nat.lt_two_pow_self (n:=k)).le 2])

/-- A single sample controls all depths at once, with arbitrary starting
residue class and arbitrary cutoff. The uniform bound is linear in the
depth and logarithmic in the number of shifts at each depth. -/
theorem joint {s L W : ℕ} (P : ℕ → Finset ℕ)
    (hs : 1 ≤ s) (hl : s ≤ 2^L) (hw : 0 < W) (a H Y D : ℕ)
    (size : ∀ k, 0 < k → #(P k) ≤ s)
    (range' : ∀ k, 0 < k → ∀ x ∈ P k, 0 < x ∧ x ≤ D*(k+1)) :
    ∃ t, t ≡ a [MOD W] ∧ ∀ k, 0 < k → ∀ x ∈ P k,
      #(outside W (t+x)) ≤ 300*(L+k+1) ∧
      (k ≤ H → ∀ p ∈ outside W (t+x), p ≤ 2*s*H ∨ Y < p) := by
  let h := H+Y+D+2*W
  let X := span s h
  let S := sites h W
  let B := avoid (banned s h P)
  let Q := Pool B S X W a
  have hbig : h < X := (dominates h).trans_le (span_ge _ _ hs)
  have hx : 2 ≤ X := (Z_two _).trans (span_ge _ _ hs)
  have hW : 2*W ≤ X := by unfold h at hbig; omega
  have hp : Plan B S X := screened W h hs size
  have hq : Q.Nonempty := by
    obtain ⟨t,hu,hv,hz⟩ := hp.choose hw (by omega) (site_free h W) a
    exact ⟨t,mem_filter.mpr ⟨mem_range.mpr hu,hv,hz⟩⟩
  have h₁ : ∀ t ∈ Q, t < X^4 := fun _ ht => mem_range.mp (mem_filter.mp ht).1
  have hd : D ≤ X := by unfold h at hbig;omega
  have hin (k) (hk : 0 < k) (x) (hx : x ∈ P k) : x ≤ X*(k+1) :=
    (range' k hk x hx).2.trans (Nat.mul_le_mul_right _ hd)
  have hh (k) (hk : 0 < k) (hn : k ≤ X^2) (x) (he : x ∈ P k) :
      ∑ t ∈ Q, (2:ℝ)^#(outside W (t+x)) ≤ #Q*2^(4*mass L k+3) := by
    refine hp.moment hw hW (site_free h W) ?_ (fun p hp => (mem_filter.mp hp).2.imp_right
      (fun h => h.1)) (options_mass W h k hl hs)
    intro t ht
    have hu := near hx (h₁ t ht) (hin k hk x he) hn
    exact ⟨Nat.add_pos_right t (range' _ hk _ he).1,hu,options_cover ht hk he hs hu⟩
  obtain ⟨t,ht,ok⟩ := select hq P (X^2) L (fun _ x t => #(outside W (t+x)))
    (fun k => 4*mass L k+3) (fun k hk => (size k hk).trans hl) hh
  refine ⟨t,(mem_filter.mp ht).2.1,fun k hk x he => ⟨?_,?_⟩⟩
  · rcases le_or_gt k (X^2) with hn|hn
    · have lk := ok _ hk hn x he
      unfold mass at lk
      omega
    exact (far hx (h₁ t ht) (hin _ hk _ he) hn (range' _ hk _ he).1).trans (by omega)
  intro hu p hn
  exact (precluded ht hk he hn hs).imp (fun gh => gh.trans (Nat.mul_le_mul_left _ hu))
    (fun gh => lt_trans ((show Y ≤ h-k by unfold h;omega).trans_lt (dominates _)) gh)


end Screen

end PrimeWords
