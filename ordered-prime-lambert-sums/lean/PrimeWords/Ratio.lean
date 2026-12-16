module

public import PrimeWords.Rough

@[expose] public section
noncomputable section
namespace PrimeWords
open Finset

namespace Screen
open CoprimeSums.Sieve
variable {w v : Weight} {r s E F : ℝ} {S T : Finset ℕ} {B : ℕ → Finset ℕ}


theorem lose {D : Finset ℕ} (h : Valid id B S) :
    V id B (S \ D) ≤ 2^#D * V id B S := by
  have hI : S ∩ D ⊆ S := inter_subset_left
  have hv : 1 ≤ (2:ℝ)^#D * V id B (S ∩ D) := by
    have h₁ : 1 ≤ (∏ _i ∈ S ∩ D, (2:ℝ)) * V id B (S ∩ D) := by
      unfold V
      rw [← prod_mul_distrib]
      apply one_le_prod₀
      intro i hi
      linarith [h.small i (hI hi)]
    rw [prod_const] at h₁
    exact h₁.trans (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (card_le_card inter_subset_right))
      (h.mono hI).bounds.1.le)
  have ha := le_mul_of_one_le_right (h.mono (sdiff_subset (s:=S) (t:=D))).bounds.1.le hv
  have hc : V id B (S \ D) * V id B (S ∩ D) = V id B S := by
    have hd : Disjoint (S \ D) (S ∩ D) :=
      disjoint_left.mpr fun _ h₁ h₂ => (mem_sdiff.mp h₁).2 (mem_inter.mp h₂).2
    unfold V
    rw [← prod_union hd,sdiff_union_inter]
  rw [mul_left_comm, hc] at ha
  exact ha

variable {W X : ℕ}

def Pool (B : ℕ → Finset ℕ) (S : Finset ℕ) (X W a : ℕ) :=
  sample id B S (X^4) W a

theorem Plan.ratio (plan : Plan B S X) (hW : 0 < W) (hw : 2*W ≤ X) (hf : Free S W)
    (a x : ℕ) (D : Finset ℕ) (hd : ∀ p ∈ D, p.Prime ∧ ¬p ∣ W)
    (h : ∏ p ∈ D, p ≤ 2*X^2) :
    (↑(#((Pool B S X W a).filter fun t => (∏ p ∈ D, p) ∣ t+x)) : ℝ) ≤
      4 * ↑(#(Pool B S X W a)) * ∏ p ∈ D, (2:ℝ)/p := by
  let f := ∏ p ∈ D, p
  have hz : 0 < f := prod_pos fun p hp => (hd p hp).1.pos
  have hc : W.Coprime f := Nat.Coprime.prod_right fun p hp =>
    ((hd p hp).1.coprime_iff_not_dvd.mpr (hd p hp).2).symm
  let b := (Nat.chineseRemainder hc a (neg f x)).val
  have inc : ((Pool B S X W a).filter fun t => f ∣ t+x) ⊆
      sample id B (S \ D) (X^4) (W*f) b := by
    intro t ht
    obtain ⟨hm,ht'⟩ := mem_filter.mp ht
    obtain ⟨hl,he,hg⟩ := mem_filter.mp hm
    have gg := (Nat.chineseRemainder hc a (neg f x)).property
    refine mem_filter.mpr ⟨hl,(Nat.modEq_and_modEq_iff_modEq_mul hc).mp
      ⟨he.trans gg.1.symm,?_⟩,fun p hp => hg p (mem_sdiff.mp hp).1⟩
    apply Nat.ModEq.trans _ gg.2.symm
    change t%f=neg f x % f
    rw [Nat.mod_eq_of_lt (neg_lt f x hz)]
    exact (neg_eq hz).mpr ht'
  have hf' : Free (S \ D) (W*f) := by
    intro p hp
    obtain ⟨hi,hj⟩ := mem_sdiff.mp hp
    exact (hf p hi).mul_left (Nat.Coprime.prod_left fun q hq =>
      (Nat.coprime_primes (hd q hq).1 (plan.prime p hi)).mpr (by rintro rfl; contradiction))
  have size : W*f ≤ X^3 := by
    calc
      W*f ≤ W*(2*X^2) := Nat.mul_le_mul_left W h
      _ = 2*W*X^2 := by ring
      _ ≤ X*X^2 := Nat.mul_le_mul_right _ hw
      _ = _ := by ring
  have htop := (plan.bound _ sdiff_subset _ b (Nat.mul_pos hW hz) size hf').2
  have hbot := (plan.bound S (by rfl) _ a hW ((Nat.le_mul_of_pos_right W hz).trans size) hf).1
  let R := C id B S (X^4) W a
  have pr : (∏ p ∈ D, (2:ℝ)/p) = 2^#D / f := by
    rw [prod_div_distrib,prod_const]; simp [f]
  rw [pr]
  refine le_trans (Nat.cast_le.mpr (card_le_card inc)) (htop.trans ?_)
  change _ ≤ 4 * R * _
  rw [Nat.cast_mul,← div_div]
  have hV : (X:ℝ)^4 / W * V id B S ≤ 2*R := by unfold R;linarith
  calc
    _ ≤ 2 * ((X:ℝ)^4/W/f) * (2^#D * V id B S) :=
      mul_le_mul_of_nonneg_left (lose plan.val) (by positivity)
    _ = 2 * ((X:ℝ)^4/W*V id B S) * (2^#D/f) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)


end Screen

end PrimeWords
