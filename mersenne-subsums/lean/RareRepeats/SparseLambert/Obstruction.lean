module

public import RareRepeats.SparseLambert.Detection

@[expose] public section
noncomputable section
namespace SparseLambert
open Finset

theorem obstruction (d S Q B T D : ℝ) (hd : 1 < d) (hs : 0 ≤ S) (hq : 1 ≤ Q)
    (hl : Q * (1 + 2*S) < d) (hb : d^3 ≤ B)
    (ht : 1 ≤ |T| * B) (hu : |T| * B ≤ 2*(d*S))
    (he : |D-T| * (B*d^3) ≤ d * (1+2*S))
    (hg : D ≠ 0 → 1 ≤ Q*|D|) : False := by
  have hd' : 0 < d := by linarith
  have hB : 0 < B := lt_of_lt_of_le (by positivity) hb
  have hsmall : Q*(d*(1+2*S)) < d^3 := by
    rw [mul_left_comm]
    apply lt_of_lt_of_le (mul_lt_mul_of_pos_left hl hd')
    nlinarith [mul_le_mul_of_nonneg_left hd.le (sq_nonneg d)]
  have he' : |D-T| * B < 1 := by
    rw [← mul_assoc] at he
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ d^3)
    rw [one_mul]
    exact he.trans_lt ((le_mul_of_one_le_left (by positivity) hq).trans_lt hsmall)
  have hne : D ≠ 0 := by
    intro h;rw [h,zero_sub,abs_neg] at he';exact ht.not_gt he'
  have hle : |D| * B ≤ d*(1+2*S) := by
    have h₁ := mul_le_mul_of_nonneg_right (abs_sub_le D T 0) hB.le
    rw [sub_zero, sub_zero, add_mul] at h₁
    linarith
  have hlow := mul_le_mul_of_nonneg_right (hg hne) hB.le
  rw [one_mul,mul_assoc] at hlow
  exact hsmall.not_ge (hb.trans (hlow.trans (mul_le_mul_of_nonneg_left hle (by linarith))))

theorem vanish (b Q d : ℕ) (a : ℕ → ℤ) (hb : 2 ≤ b) (hQ : 0 < Q)
    (ha : Summable (mass a)) (hg : Grid Q (series b a 0)) (hd : 1 < d)
    (h₀ : 2^20 ≤ d.sqrt) (hl : 16*256^256 < d)
    (hd' : (Q:ℝ)*(1+2 * ∑' j, mass a j) < d) : a d = 0 := by
  by_contra hne
  obtain ⟨h,hh,ht,hb',D,hD,he⟩ := detection b Q d a hb ha hg hd h₀ hl
  have hp : 0 < d := by omega
  have hu := scaled b d (d-h) hb hp
  rw [Nat.mod_eq_of_lt (by omega : d-h < d),Nat.sub_sub_self ht.le] at hu
  have h₁ : (1:ℝ) ≤ |(a d:ℝ)| := by exact_mod_cast Int.one_le_abs hne
  have h₂ : |(a d:ℝ)| ≤ d * ∑' j, mass a j := by
    have hm := ha.le_tsum d (fun j _ => mass_pos a j)
    rw [mass,div_le_iff₀ (by positivity : (0:ℝ)<d),mul_comm] at hm
    exact hm
  apply obstruction d _ Q ((b:ℝ)^h) _ D (by exact_mod_cast hd) (tsum_nonneg (mass_pos a))
    (by exact_mod_cast hQ) hd' (by exact_mod_cast hb') _ _ he (grid_lower Q hQ D hD)
  · rw [term,abs_mul,abs_of_nonneg (nonnegative b d (d-h) hb),mul_assoc]
    exact one_le_mul_of_one_le_of_one_le h₁ hu.1
  · rw [term,abs_mul,abs_of_nonneg (nonnegative b d (d-h) hb),mul_assoc,mul_comm 2]
    exact mul_le_mul h₂ hu.2 (by have := hu.1;linarith) ((abs_nonneg _).trans h₂)

end SparseLambert
