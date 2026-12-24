module

public import RareRepeats.LambertVariation.Tests

@[expose] public section
noncomputable section
namespace LambertVariation.Cube
open Finset Real Filter
open scoped Classical

open Sieve

theorem shrink {c : ℝ} (hc : 0 < c) (B : ℝ) :
    ∀ᶠ t : ℝ in atTop, B ≤ exp (c*t) := by
  filter_upwards [eventually_ge_atTop (B/c)] with t ht
  linarith [(div_le_iff₀ hc).mp ht,add_one_le_exp (c*t)]

theorem recover {c : ℝ} (hc : 0 < c) (B : ℝ) :
    ∀ᶠ t : ℝ in atTop, B*exp (-c*t) ≤ exp (-256*√t) := by
  have hc' : 0 < c/2 := by positivity
  filter_upwards [shrink hc' B,eventually_ge_atTop ((256/(c/2))^2)] with t h ht
  have ht' := (le_sqrt (by positivity : (0:ℝ) ≤ 256/(c/2))
    (le_trans (sq_nonneg _) ht)).mpr ht
  have h1 := (div_le_iff₀ hc').mp ht'
  have h2 := mul_le_mul_of_nonneg_right h1 (sqrt_nonneg t)
  rw [mul_right_comm _ (c/2),mul_self_sqrt (le_trans (sq_nonneg _) ht)] at h2
  refine le_trans (mul_le_mul_of_nonneg_right h (exp_pos _).le) ?_
  rw [← exp_add,exp_le_exp]
  linarith

def Thin (B : ℝ → ℕ → Prop) :=
  ∀ (M : ℕ) (ε : ℝ), 0 < ε → ∀ᶠ t : ℝ in atTop, ∀ D : Sample, D.t = t →
    D.R = Sieve.length t → D.W ≤ M → D.Loss (B t) ε

namespace Thin
variable {B B' : ℝ → ℕ → Prop}

theorem mono (h : Thin B)
    (hu : ∀ᶠ t : ℝ in atTop, ∀ n < Sieve.length t, B' t n → B t n) :
    Thin B' := by
  intro M ε he
  filter_upwards [h M ε he,hu] with t h1 h2 D hd hr hw
  exact (h1 D hd hr hw).mono fun n hn => h2 n (hr ▸ (D.mem.mp hn).1)

theorem union (h : Thin B) (h' : Thin B') : Thin (fun t n => B t n ∨ B' t n) := by
  intro M ε he
  filter_upwards [h M (ε/2) (by positivity),h' M (ε/2) (by positivity)] with t h1 h2 D hd hr hw
  exact ((h1 D hd hr hw).union (h2 D hd hr hw)).weaken (by linarith)

theorem empty : Thin (fun _ _ => False) := fun _ _ he =>
  Eventually.of_forall fun _ D _ _ _ => by
    simpa [Sample.Loss,mark] using mul_nonneg D.base_nn he.le

theorem any {ι : Type} {T : Finset ι} {P : ι → ℝ → ℕ → Prop}
    (h : ∀ i ∈ T, Thin (P i)) : Thin (fun t n => ∃ i ∈ T, P i t n) := by
  induction T using Finset.induction_on with
  | empty => simpa using empty
  | @insert i T hi ih =>
    simpa only [exists_mem_insert] using (h i (mem_insert_self _ _)).union
      (ih fun j hj => h j (mem_insert_of_mem hj))

theorem power {c : ℝ} (hc : 0 < c) (A : ℝ)
    (h : ∀ᶠ t : ℝ in atTop, ∀ D : Sample, D.t = t → D.R = Sieve.length t →
      ∑ n ∈ D.pool, mark (B t n) ≤ D.R * (A*exp (-c*t))) : Thin B := by
  intro M ε he
  filter_upwards [h,recover hc (A*M/ε)] with t h1 h2 D hd hr hw
  have hv := (stratified D.legal D.ht).1
  rw [hd] at hv
  have hw0 := D.hw
  have hM := hw0.trans_le hw
  have h3 : A*exp (-c*t) ≤ vol D.A D.S * ε / M := by
    rw [le_div_iff₀ (by positivity)]
    rw [div_mul_eq_mul_div,div_le_iff₀ he] at h2
    exact le_trans (by linarith : A*exp (-c*t)*M ≤ exp (-256*√t)*ε)
      (mul_le_mul_of_nonneg_right hv he.le)
  refine (h1 D hd hr).trans ?_
  rw [Sample.base,div_mul_eq_mul_div,div_mul_eq_mul_div]
  have hp := (exp_pos _).le.trans hv
  exact (mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℝ) ≤ D.R)).trans
    (by rw [← mul_div_assoc,← mul_assoc]; gcongr)

end Thin
end LambertVariation.Cube
