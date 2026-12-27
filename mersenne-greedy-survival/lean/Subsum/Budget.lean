module
public import Subsum.Packing

@[expose] public section
set_option maxHeartbeats 1000000
noncomputable section
namespace Subsum
open Finset

variable {R C m h L H D : ℝ}

theorem budget (hr : 4096 ≤ R) (hh : h ≤ R) (hl : L ≤ R) (hc : C ≤ R)
    (hh' : 0 ≤ h) (hl' : 0 ≤ L) (hc' : 0 ≤ C) (hH : 1 ≤ H)
    (hm : H*R^10 ≤ m) (hd : m*R^4 ≤ D) (hd' : R^42 ≤ D) :
    C*(2/D*(m+L+1) +
      (((R^8*L+1)*2*((2*h+1) * (R^8*((R^8+1)/D * (2*(R^8*L+L)+1)))) +
       ((2*L+1)*2/R^8)*((2*h+1)*C)))) + C/R^3 +
      (H*R^3*L)*(L*(C*(2/m))) ≤ 1/4 := by
  have hR : 1 ≤ R := by linarith
  have hp : 0 < R := by linarith
  have hq : 0 < H := by linarith
  have h₁ : R ≤ m := by
    calc
      R ≤ R^10 := le_self_pow₀ hR (by decide)
      _ ≤ H*R^10 := le_mul_of_one_le_left (by positivity) hH
      _ ≤ m := hm
  have hmp : 0 < m := hp.trans_le h₁
  have hdp : 0 < D := lt_of_lt_of_le (by positivity) hd
  have red (a : ℝ) (hb : a ≤ 128) (k : ℕ) (hk : 1 ≤ k) :
      a/R^k ≤ 128/R := by
    exact div_le_div₀ (by norm_num) hb hp (le_self_pow₀ hR (by omega))
  have hb : C*(2/D*(m+L+1)) ≤ 6/R^3 := by
    calc
      _ ≤ R*(2/(m*R^4)*(3*m)) := by gcongr; linarith
      _ = _ := by field_simp; ring
  have ht : 2*h+1 ≤ 3*R := by linarith
  have hu : 2*L+1 ≤ 3*R := by linarith
  have hj : R^8+1 ≤ 2*R^8 := by linarith [one_le_pow₀ hR (n:=8)]
  have hv : R^8*L ≤ R^9 := by rw [pow_succ R 8]; gcongr
  have hf : R^8*L+1 ≤ 2*R^9 := by linarith [one_le_pow₀ hR (n:=9)]
  have hg : 2*(R^8*L+L)+1 ≤ 5*R^9 := by
    linarith [show R ≤ R^9 from le_self_pow₀ hR (by decide)]
  have h₂ : C*((R^8*L+1)*2*((2*h+1) * (R^8*((R^8+1)/D * (2*(R^8*L+L)+1))))) ≤
      120/R^6 := by
    calc
      _ ≤ R*((2*R^9)*2*((3*R)*(R^8*((2*R^8)/R^42*(5*R^9))))) := by gcongr
      _ = _ := by field_simp; ring
  have h₃ : C*(((2*L+1)*2/R^8)*((2*h+1)*C)) ≤ 18/R^4 := by
    calc
      _ ≤ R*(((3*R)*2/R^8)*((3*R)*R)) := by gcongr
      _ = _ := by field_simp; ring
  have h₄ : C/R^3 ≤ 1/R^2 := by
    calc
      _ ≤ R/R^3 := by gcongr
      _ = _ := by field_simp
  have h₅ : (H*R^3*L)*(L*(C*(2/m))) ≤ 2/R^4 := by
    calc
      _ ≤ (H*R^3*R)*(R*(R*(2/(H*R^10)))) := by gcongr
      _ = _ := by field_simp
  have hz : 5*(128/R) ≤ 1/4 := by field_simp; linarith
  linarith only [hz,hb.trans (red 6 (by norm_num) 3 (by decide)),
    h₂.trans (red 120 (by norm_num) 6 (by decide)),
    h₃.trans (red 18 (by norm_num) 4 (by decide)),
    h₄.trans (red 1 (by norm_num) 2 (by decide)),
    h₅.trans (red 2 (by norm_num) 4 (by decide))]

end Subsum
