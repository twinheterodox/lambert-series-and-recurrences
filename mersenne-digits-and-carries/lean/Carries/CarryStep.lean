module
public import Carries.Definitions
public import Carries.Alone

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory
open scoped Classical

variable {b q s i : ℕ} {Δ : ℕ → ℤ}

lemma run_steps (a n : ℕ)
    (hh : ∀ j, a ≤ j → j < a+n → Δ (j+1) = b * Δ j) :
    Δ (a+n) = (b:ℤ)^n * Δ a := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← Nat.add_assoc,hh (a+n) (by omega) (by omega),ih (by
      intro j hj hk; exact hh j hj (by omega)),pow_succ]
    ring

lemma small_run {n : ℕ} {z : ℤ} (hb : 2 ≤ b) (hs : s ≤ n)
    (hh : |(b:ℤ)^n * z| < 2^s) : z = 0 := by
  by_contra hn
  have hp : (2:ℤ)^s ≤ (b:ℤ)^n :=
    (pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 2) hs).trans
      (pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hb) _)
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (b:ℤ)^n)] at hh
  exact hh.not_ge (hp.trans (le_mul_of_one_le_right (by positivity) (by have := abs_pos.mpr hn; omega)))

lemma isolated_step (hb : 2 ≤ b) (hi : s ≤ i) (hj : i < 7*s)
    (hh : ∀ j < 8*s, j ≠ i → Δ (j+1) = b * Δ j)
    (hl : |Δ s| < 2^s) (hr : |Δ (8*s)| < 2^s) :
    Δ (i+1) = b * Δ i := by
  have ha := run_steps (Δ := Δ) (b := b) 0 s fun j _ h => hh j (by omega) (by omega)
  rw [zero_add] at ha
  rw [ha] at hl
  have hz := small_run hb le_rfl hl
  have hx := run_steps (Δ := Δ) (b := b) 0 i fun j _ h => hh j (by omega) (by omega)
  rw [zero_add,hz,mul_zero] at hx
  have hy := run_steps (Δ := Δ) (b := b) (i+1) (8*s-(i+1)) fun j h k =>
    hh j (by omega) (by omega)
  rw [Nat.add_sub_of_le (by omega : i+1 ≤ 8*s)] at hy
  rw [hy] at hr
  rw [small_run hb (by omega) hr,hx,mul_zero]

def high (H : Cut → ℤ) (s : ℕ) := {u | (2:ℤ)^s ≤ 2*|H u|}

lemma low_diff {H : Cut → ℤ} {u v : Cut} (hu : u ∉ high H s) (hv : v ∉ high H s) :
    |H u - H v| < 2^s := by
  simp only [high,Set.mem_ofPred_eq,not_le] at hu hv
  linarith [abs_sub (H u) (H v)]

def obey (b q : ℕ) (H T : Cut → ℤ) (L : ℕ) (u : Cut) :=
  ∀ j < L, H (u + ↑(j+1:ℕ)) = b * H (u+j) - q * T (u + ↑(j+1:ℕ))

lemma Rec.steps {H T} (h : Rec b q H T) (L) : ∀ᵐ u ∂μ, obey b q H T L u := by
  have he (i : ℕ) := (measurePreserving_add_right μ (i:Cut)).quasiMeasurePreserving.ae h
  filter_upwards [ae_all_iff.mpr he] with u hu
  intro j _
  rw [Nat.cast_add_one,← add_assoc]
  exact hu j

end Carries
