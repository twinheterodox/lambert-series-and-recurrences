module
public import Multiplicity.Harmonic
public import Multiplicity.Window

@[expose] public section
namespace Multiplicity.Primes
open Finset E257.Sieve Real Filter
noncomputable section

def Tame (f : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, ∃ k : ℕ, 0 ≤ C ∧ ∀ j : ℕ, 2 ≤ j → 0 ≤ f j ∧ f j ≤ C*j^k

variable {f g : ℕ → ℝ}

theorem Tame.nn (hf : Tame f) {j : ℕ} (hj : 2 ≤ j) : 0 ≤ f j := by
  obtain ⟨_,_,_,h⟩ := hf
  exact (h j hj).1

theorem constant (c : ℝ) (hc : 0 ≤ c) : Tame fun _ => c :=
  ⟨c,0,hc,fun _ _ => ⟨hc,by simp⟩⟩

theorem index : Tame fun j => (j:ℝ) :=
  ⟨1,1,zero_le_one,fun j _ => ⟨Nat.cast_nonneg _,by simp⟩⟩

theorem Tame.mul (hf : Tame f) (hg : Tame g) : Tame fun j => f j*g j := by
  obtain ⟨A,k,ha,hf⟩ := hf
  obtain ⟨B,m,hb,hg⟩ := hg
  refine ⟨A*B,k+m,by positivity,fun j hj => ?_⟩
  obtain ⟨hf₀,hf₁⟩ := hf j hj
  obtain ⟨hg₀,hg₁⟩ := hg j hj
  exact ⟨by positivity,(mul_le_mul hf₁ hg₁ hg₀ (by positivity)).trans_eq (by rw [pow_add]; ring)⟩

theorem Tame.add (hf : Tame f) (hg : Tame g) : Tame fun j => f j+g j := by
  obtain ⟨A,k,ha,hf⟩ := hf
  obtain ⟨B,m,hb,hg⟩ := hg
  refine ⟨A+B,k+m,by positivity,fun j hj => ?_⟩
  obtain ⟨hf₀,hf₁⟩ := hf j hj
  obtain ⟨hg₀,hg₁⟩ := hg j hj
  have hj₁ : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  rw [add_mul]
  exact ⟨by positivity,add_le_add (hf₁.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hj₁ (by omega)) ha)) (hg₁.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hj₁ (by omega)) hb))⟩

theorem Tame.pow (hf : Tame f) (n : ℕ) : Tame fun j => f j^n := by
  obtain ⟨A,k,ha,hf⟩ := hf
  refine ⟨A^n,k*n,by positivity,fun j hj => ?_⟩
  obtain ⟨hf₀,hf₁⟩ := hf j hj
  rw [pow_mul,← mul_pow]
  exact ⟨pow_nonneg hf₀ _,pow_le_pow_left₀ hf₀ hf₁ n⟩

theorem Tame.sum (hf : Tame f) : Summable (fun j : ℕ => f (j+2)*(1/2:ℝ)^j) := by
  obtain ⟨C,k,_,h⟩ := hf
  have ht : Summable (fun j : ℕ => f j*(1/2:ℝ)^j) := by
    apply Summable.of_norm_bounded_eventually ((summable_pow_mul_geometric_of_norm_lt_one k
      (by norm_num : ‖(1/2:ℝ)‖ < 1)).mul_left C)
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [eventually_ge_atTop 2] with j hj
    obtain ⟨hf₀,hf₁⟩ := h j hj
    rw [Real.norm_of_nonneg (by positivity),← mul_assoc]
    exact mul_le_mul_of_nonneg_right hf₁ (by positivity)
  refine (((summable_nat_add_iff 2).mpr ht).mul_right 4).congr ?_
  intro j
  simp only [pow_add]
  ring

def bill (f : ℕ → ℝ) (j : ℕ) :=
  (j:ℝ)^3 + (f j * (2^60 * 60000000*j)) *
    (16*j*(f j*2)*(3200001*j^10))^(2^62:ℕ)

theorem Tame.bill (hf : Tame f) : Tame (Primes.bill f) :=
  (index.pow 3).add ((hf.mul ((constant (2^60*60000000) (by positivity)).mul index)).mul
    (((((constant 16 (by norm_num)).mul index).mul (hf.mul (constant 2 (by norm_num)))).mul
      ((constant 3200001 (by norm_num)).mul (index.pow 10))).pow (2^62)))

end
end Multiplicity.Primes
