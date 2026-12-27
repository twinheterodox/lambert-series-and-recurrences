module
public import Subsum.Exceptional

@[expose] public section

noncomputable section
namespace Subsum
open Finset

variable {Q : ℕ}

theorem phi_weight (Q : ℕ) : Q*Q ≤ 16 * ∑ d ∈ Icc 1 Q, d.totient := by
  let I := Icc 1 Q
  let f (q d : ℕ) := if d ∣ q then d.totient else 0
  have hh (q) (hq : q ∈ I) : ∑ d ∈ I, f q d = q := by
    have he : I.filter (· ∣ q) = q.divisors := by
      ext d
      rw [mem_filter,Nat.mem_divisors]
      have hv := mem_Icc.mp hq
      exact ⟨fun h => ⟨h.2,by omega⟩, fun h =>
        ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors (Nat.mem_divisors.mpr h),
          (Nat.le_of_dvd hv.1 h.1).trans hv.2⟩,h.1⟩⟩
    unfold f
    rw [← sum_filter,he,Nat.sum_totient]
  have hk (d) (hd : d ∈ I) :
      ∑ q ∈ I, f q d ≤ (if d ≤ Q/4 then Q else 0) + 4*d.totient := by
    have hp := (mem_Icc.mp hd).1
    unfold f
    rw [← sum_filter,sum_const,smul_eq_mul]
    refine (Nat.mul_le_mul_right _ (multiples_cap hp (filter_subset ..)
      (fun _ h => (mem_filter.mp h).2))).trans ?_
    split
    · exact ((Nat.mul_le_mul_left _ (Nat.totient_le d)).trans (by rw [mul_comm]; exact Nat.mul_div_le Q d)).trans
        (Nat.le_add_right ..)
    · rw [zero_add]
      apply Nat.mul_le_mul_right
      have : Q / d < 5 := (Nat.div_lt_iff_lt_mul hp).mpr (by omega)
      omega
  have h := sum_le_sum hk
  rw [sum_comm,sum_congr rfl hh,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,
    ← mul_sum] at h
  have he : I.filter (· ≤ Q/4) = Icc 1 (Q/4) := by
    ext
    simp only [mem_filter,I,mem_Icc]
    omega
  rw [he, Nat.card_Icc] at h
  have hs : (∑ q ∈ I, q) * 2 = (Q+1)*Q := by
    have hu : insert 0 I = range (Q+1) := by
      ext; simp only [mem_insert,I,mem_Icc,mem_range]; omega
    have ht := sum_range_id_mul_two (Q+1)
    rw [← hu,sum_insert (by simp [I]),zero_add, Nat.add_sub_cancel] at ht
    exact ht
  change _ ≤ 16 * ∑ d ∈ I, d.totient
  rw [Nat.add_sub_cancel] at h
  linarith [Nat.mul_le_mul_right Q (Nat.mul_div_le Q 4)]

def family (Q : ℕ) (ev : Bool) :=
  (Icc 1 Q).filter (fun q => ev = false ∨ Even q)

theorem family_weight (hq : 2 ≤ Q) (ev : Bool) :
    (Q:ℝ)^2 ≤ 144 * ∑ q ∈ family Q ev, (q.totient:ℝ) := by
  have he : (Icc 1 (Q/2)).image (2*·) ⊆ family Q ev := by
    intro q hq
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hq
    have := mem_Icc.mp hd
    exact mem_filter.mpr ⟨mem_Icc.mpr (by omega),.inr (even_two_mul d)⟩
  have hs := sum_le_sum_of_subset he (f:=Nat.totient)
  rw [sum_image (mul_right_injective₀ (by decide : (2:ℕ) ≠ 0)).injOn] at hs
  have hh (d : ℕ) (_ : d ∈ Icc 1 (Q/2)) : d.totient ≤ (2*d).totient := by
    simpa using Nat.totient_super_multiplicative 2 d
  have ht := (sum_le_sum hh).trans hs
  have hu := Nat.mul_le_mul (by omega : Q ≤ 3*(Q/2)) (by omega : Q ≤ 3*(Q/2))
  have hx : Q^2 ≤ 144 * ∑ q ∈ family Q ev, q.totient := by linarith [phi_weight (Q/2)]
  exact_mod_cast hx

end Subsum
