module

public import RareRepeats.SparseLambert.Growth
public import RareRepeats.SparseLambert.Select

@[expose] public section
noncomputable section
namespace SparseLambert
open Finset

theorem offset (b d : ℕ) (hb : 2 ≤ b) (hd : 0 < d) (h₀ : 2^20 ≤ d.sqrt) :
    3*(Nat.log 2 d+1) ≤ d.sqrt ∧ d^3 ≤ b^(3*(Nat.log 2 d+1)) := by
  refine ⟨Nat.le_of_lt_succ (scale d _ hd h₀ (Nat.lt_succ_self _)).1,?_⟩
  rw [mul_comm,pow_mul]
  exact Nat.pow_le_pow_left ((Nat.lt_pow_succ_log_self (by decide : 1<2) d).le.trans
    (Nat.pow_le_pow_left hb _)) 3

theorem decay (b e n t d s : ℕ) (I : Finset ℕ) (hb : 2 ≤ b) (he : 0 < e)
    (hd : 0 < d) (h₀ : 2^20 ≤ d.sqrt) (ht : t ≤ d) (hi : I ⊆ d.primeFactors)
    (hn : Fits e (corner t d s I) n) (hu : d.sqrt < e-n%e) :
    (e:ℝ)*kernel b e n * (b:ℝ)^(3*(Nat.log 2 d+1)) * (d:ℝ)^3 ≤ 2 := by
  let u := e-n%e
  have hp : 0 < u := by unfold u;omega
  have hz : e ∣ n+u := by
    have := (Nat.mod_modEq n e).symm.add_right u
    rw [show n%e+u=e from Nat.add_sub_of_le (Nat.mod_lt n he).le] at this
    exact (this.dvd_iff (dvd_refl _)).mpr (dvd_refl _)
  have hv := volume hn ht hi u hp hz
  let h := 3*(Nat.log 2 d+1)
  obtain ⟨hh,hw⟩ := scale d u hd h₀ hu
  have hh' : e*d^3 ≤ 2^(u-h) := by
    apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < 2^h)
    rw [← pow_add,Nat.sub_add_cancel hh.le]
    exact le_trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hv)) hw
  have ha : (e:ℝ)*d^3*b^h ≤ (b:ℝ)^u := by
    exact_mod_cast (show e*d^3*b^h ≤ b^u from
      calc
        _ ≤ b^(u-h)*b^h := Nat.mul_le_mul_right _ (hh'.trans (Nat.pow_le_pow_left hb _))
        _ = _ := by rw [← pow_add,Nat.sub_add_cancel hh.le])
  calc
    _ = kernel b e n * ((e:ℝ)*d^3*b^h) := by unfold h;ring
    _ ≤ kernel b e n * (b:ℝ)^u := mul_le_mul_of_nonneg_left ha (nonnegative b e n hb)
    _ ≤ 2 := (scaled b e n hb he).2

theorem uniform (b d : ℕ) (hb : 2 ≤ b) (hd : 0 < d) (h₀ : 2^20 ≤ d.sqrt) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ e n t s : ℕ, ∀ I ⊆ d.primeFactors,
      0 < e → t ≤ d → Fits e (corner t d s I) n → (e:ℝ)*kernel b e n ≤ L := by
  let R := (2*d+d.sqrt)^(d.primeFactors.card+1)
  have hR : 0 < R := by unfold R;positivity
  refine ⟨2*R,by positivity,?_⟩
  intro e n t s I hi he ht hn
  have hx := nonnegative b e n hb
  rcases lt_or_ge d.sqrt (e-n%e) with hu|hu
  · calc
      _ ≤ (e:ℝ)*kernel b e n * (b:ℝ)^(3*(Nat.log 2 d+1)) * (d:ℝ)^3 := by
        have h₁ : (1:ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
        have h₂ : (1:ℝ) ≤ d := by exact_mod_cast hd
        apply le_trans _ (le_mul_of_one_le_right (by positivity) (one_le_pow₀ h₂))
        exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ h₁)
      _ ≤ 2 := decay b e n t d s I hb he hd h₀ ht hi hn hu
      _ ≤ _ := le_mul_of_one_le_right (by norm_num) (by exact_mod_cast hR)
  have hz : e ∣ n+(e-n%e) := by
    have := (Nat.mod_modEq n e).symm.add_right (e-n%e)
    rw [Nat.add_sub_of_le (Nat.mod_lt n he).le] at this
    exact (this.dvd_iff (dvd_refl _)).mpr (dvd_refl _)
  have hv : e ≤ R := (volume hn ht hi _ (Nat.sub_pos_of_lt (Nat.mod_lt n he)) hz).trans
    (Nat.pow_le_pow_left (by omega) _)
  have h₁ : (1:ℝ) ≤ b := by exact_mod_cast (by omega : 1 ≤ b)
  have hk := (le_mul_of_one_le_right hx (one_le_pow₀ (n := e-n%e) h₁)).trans (scaled b e n hb he).2
  rw [mul_comm 2]
  exact mul_le_mul (by exact_mod_cast hv) hk hx (by positivity)

end SparseLambert
