module

public import PrimeWords.Sites

@[expose] public section
noncomputable section
namespace PrimeWords
open Finset

namespace Screen
open CoprimeSums.Sieve
variable {w v : Weight} {r s E F : ℝ} {S T : Finset ℕ} {B : ℕ → Finset ℕ}


def outside (W y : ℕ) := y.primeFactors.filter fun p => ¬p ∣ W

theorem factor_bound {b y j : ℕ} (hb : 1 < b) (hy : y ≠ 0)
    (h : S ⊆ y.primeFactors) (hl : ∀ p ∈ S, b ≤ p) (hu : y ≤ b^j) : #S ≤ j := by
  apply (Nat.pow_le_pow_iff_right hb).mp
  calc
    b ^ #S = ∏ _p ∈ S, b := by rw [prod_const]
    _ ≤ ∏ p ∈ S, p := prod_le_prod hl
    _ ≤ y := Nat.le_of_dvd (Nat.pos_of_ne_zero hy)
      ((prod_dvd_prod_of_subset _ _ id h).trans (Nat.prod_primeFactors_dvd y))
    _ ≤ _ := hu

/-- Uniform in the prescribed modulus and in the lower bound on the remaining primes. -/
theorem rough_sample {W s : ℕ} (P : Finset ℕ) (hs : 1 ≤ s) (hp : #P ≤ s)
    (hW : 0 < W) (incl : ∀ p : ℕ, p.Prime → p ≤ 2*s → p ∣ W) (r N : ℕ) :
    ∃ t, N < t ∧ t ≡ r [MOD W] ∧ ∀ x ∈ P, #(outside W (t+x)) ≤ 20000*s ∧
      ∀ p ∈ outside W (t+x), N < p := by
  let c := W*(N+1)
  let h := c + P.sup id + W
  let X := span s h
  let A := fun _p : ℕ => P.image (fun x => c+x)
  have weak : ∀ p, #(A p) ≤ s := fun _ => card_image_le.trans hp
  have sm : ∀ p ∈ sites h W, 2 * #(A p) ≤ p := by
    intro p ht
    have g := (site_iff.mp ht).2
    have h' : ¬ p ≤ 2*s := fun hu => g.2 (incl p g.1 hu)
    exact (Nat.mul_le_mul_left 2 (weak p)).trans (by omega)
  have lim : ∀ p ∈ sites h W, ∀ t, t < h → Z t < p → #(A p) ≤ s*(0+h-t) :=
    fun p _ t ht _ => (weak p).trans (Nat.le_mul_of_pos_right _ (by omega))
  have hZ := dominates h
  have hx : h < X := hZ.trans_le (span_ge s h hs)
  have h2 : 2 ≤ X := (Z_two _).trans (span_ge _ _ hs)
  have ha : W ≤ X := by unfold h at hx; omega
  obtain ⟨a,h₁,h₂,h₃⟩ := (avoid_plan hs A sm lim).choose hW ha (site_free _ _) r
  have hc : N < c := Nat.lt_succ_self N |>.trans_le (Nat.le_mul_of_pos_left _ hW)
  have cm : a+c ≡ a [MOD W] := by
    have ha := (Nat.modEq_zero_iff_dvd.mpr (show W ∣ c from dvd_mul_right _ _)).add_left a
    simpa using ha
  refine ⟨a+c,by omega,cm.trans h₂,fun x hm => ?_⟩
  have hi : x ≤ P.sup id := le_sup (f:=id) hm
  have big : ∀ p ∈ outside W (a+c+x), Z h < p := by
    intro p hh
    obtain ⟨he,hn⟩ := mem_filter.mp hh
    obtain ⟨pr,hd,_⟩ := Nat.mem_primeFactors.mp he
    by_contra! hq
    have l : 2 < p := by
      by_contra! hl
      exact hn (incl p pr (by omega))
    have H := (site_iff (h:=h)).mpr ⟨⟨l,hq⟩,pr,hn⟩
    exact good_shift h₃ H (x:=c+x) (mem_image_of_mem _ hm) (by rwa [← add_assoc])
  have hb : N ≤ h := by unfold h;omega
  refine ⟨factor_bound (b:=Z h) (Z_two h) (by omega) (filter_subset _ _)
    (fun p hp => (big p hp).le) ?_,fun p he => (hb.trans_lt hZ).trans (big p he)⟩
  have hx' : c + x < X := by unfold h at hx;omega
  have hv : X^4*2 ≤ X^5 := by rw [pow_succ X 4];gcongr
  have h4 : X ≤ X^4 := Nat.le_self_pow (by decide) _
  rw [show 20000*s = 4000*s*5 by omega,pow_mul]
  change a < X^4 at h₁
  change a+c+x ≤ X^5
  omega


end Screen

end PrimeWords
