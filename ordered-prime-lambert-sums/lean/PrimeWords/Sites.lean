module

public import PrimeWords.Sift
public import Mathlib.Data.Nat.Squarefree

@[expose] public section
noncomputable section
namespace PrimeWords
open Finset

namespace Screen
open CoprimeSums.Sieve
variable {w v : Weight} {r s E F : ℝ} {S T : Finset ℕ} {B : ℕ → Finset ℕ}


def sites (h W : ℕ) := (Ioc 2 (Z h)).filter fun p => p.Prime ∧ ¬p ∣ W

theorem site_iff {p h W : ℕ} :
    p ∈ sites h W ↔ (2 < p ∧ p ≤ Z h) ∧ p.Prime ∧ ¬p ∣ W := by
  simp [sites]

theorem site_free (h W : ℕ) : Free (sites h W) W := by
  intro p hp
  obtain ⟨_,hp,hp'⟩ := site_iff.mp hp
  exact (hp.coprime_iff_not_dvd.mpr hp').symm

def neg (p x : ℕ) := (p-x%p)%p

theorem neg_lt (p x : ℕ) (hp : 0 < p) : neg p x < p := Nat.mod_lt _ hp

theorem neg_eq {p x a : ℕ} (hp : 0 < p) :
    a % p = neg p x ↔ p ∣ a + x := by
  have he : p - x % p + x ≡ 0 [MOD p] := by
    have h := (Nat.mod_modEq x p).add_left (p-x%p)
    rw [Nat.sub_add_cancel (Nat.mod_lt _ hp).le] at h
    exact h.symm.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))
  change a ≡ p-x%p [MOD p] ↔ _
  rw [← Nat.modEq_zero_iff_dvd]
  exact ⟨fun h => (h.add_right x).trans he,fun h => (h.trans he.symm).add_right_cancel' _⟩

def avoid (A : ℕ → Finset ℕ) (p : ℕ) := (A p).image (neg p)

theorem avoid_plan {s h W : ℕ} (hs : 1 ≤ s) (A : ℕ → Finset ℕ)
    (sm : ∀ p ∈ sites h W, 2 * #(A p) ≤ p)
    (lim : ∀ p ∈ sites h W, ∀ t, t < h → Z t < p → #(A p) ≤ s*(0+h-t)) :
    Plan (avoid A) (sites h W) (span s h) := by
  have hp (p) (h : p ∈ sites h W) := (site_iff.mp h).2.1
  apply plan hs _ _ hp
  · refine ⟨fun i hi => (hp i hi).pos,?_,?_,?_⟩
    · intro i hi r hr
      obtain ⟨x,_,rfl⟩ := mem_image.mp hr
      exact neg_lt i x (hp i hi).pos
    · intro i hi
      have hx : 2 * #(avoid A i) ≤ i :=
        (Nat.mul_le_mul_left _ card_image_le).trans (sm i hi)
      have hpos := (hp i hi).pos
      simp only [p,id_eq]
      rw [div_le_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm]
      exact_mod_cast hx
    · intro i hi j hj hij
      exact (Nat.coprime_primes (hp i hi) (hp j hj)).mpr hij
  intro i hi
  have ht := (site_iff.mp hi).1
  exact ⟨ht.1,ht.2,fun t hh hu => card_image_le.trans (lim i hi t hh hu)⟩

theorem Plan.choose {W X : ℕ} (H : Plan B S X) (hW : 0 < W)
    (hx : W ≤ X) (hf : Free S W) (a : ℕ) :
    ∃ t, t < X^4 ∧ t ≡ a [MOD W] ∧ ∀ p ∈ S, t%p ∉ B p := by
  have hz : 0 < X := hW.trans_le hx
  have h := (H.bound S (by rfl) W a hW (hx.trans (Nat.le_self_pow (by decide) _)) hf).1
  have hv := H.val.bounds.1
  have hh : 0 < C id B S (X^4) W a := lt_of_lt_of_le (by positivity) h
  have hm : 0 < #(sample id B S (X^4) W a) := by exact_mod_cast (show (0:ℝ) < ↑(#(sample id B S (X^4) W a)) from hh)
  obtain ⟨t,ht⟩ := card_pos.mp hm
  exact ⟨t,mem_range.mp (mem_filter.mp ht).1,(mem_filter.mp ht).2⟩

theorem good_shift {h W t : ℕ} {A : ℕ → Finset ℕ}
    (ht : ∀ p ∈ sites h W, t%p ∉ avoid A p) {p : ℕ} (hp : p ∈ sites h W)
    {x : ℕ} (hx : x ∈ A p) : ¬p ∣ t+x := by
  intro hd
  exact ht p hp (mem_image.mpr ⟨x,hx,((neg_eq (site_iff.mp hp).2.1.pos).mpr hd).symm⟩)

theorem dominates (b : ℕ) : b < Z b :=
  lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by decide)
    (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by decide) _)))


end Screen

end PrimeWords
