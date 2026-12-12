module

public import QZeta3.DenominatorDescent
public import LambertAlgebraic.Basic

@[expose] public section
noncomputable section
namespace LambertAlgebraic
open Polynomial QZeta3.Generic
variable {z : ℂ} {K i m : ℕ}

theorem norm_base (hz : 1 < ‖z‖) : z ≠ 0 := by
  intro h; norm_num [h] at hz

theorem no_root (hz : 1 < ‖z‖) {n : ℕ} (hn : 0 < n) : z^n ≠ 1 := by
  have ht : 1 < ‖z^n‖ := by rw [norm_pow];exact one_lt_pow₀ hz hn.ne'
  exact fun h ↦ by simp [h] at ht

theorem localization (hz : 1 < ‖z‖) (K : ℕ) :
    LocalizationData (regularAt z) (RatFunc.X : RatFunc ℂ) K :=
  ⟨base_mem_regularAt _,inv_base_mem_regularAt _ (norm_base hz),
   fun n hn ↦ inv_geometric_mem_regularAt _ n (no_root hz (Finset.mem_Icc.mp hn).1)⟩

def Laurent (K i m : ℕ) (A : ℤ[X]) : Prop :=
  intPolynomialMap (𝕜 := ℂ) (X^m) *
    (intPolynomialMap (cyclotomicClearing K) *
      (Delta (RatFunc.X : RatFunc ℂ) K).coeff i) = intPolynomialMap A

theorem eval_int (A : ℤ[X]) (z : ℂ) :
    RatFunc.eval (RingHom.id ℂ) z (intPolynomialMap A) = aeval z A := by
  change RatFunc.eval (RingHom.id ℂ) z
    (algebraMap ℂ[X] (RatFunc ℂ) (A.map (Int.castRingHom ℂ))) = _
  rw [RatFunc.eval_algebraMap]
  simp [Polynomial.eval_map,Polynomial.aeval_def]

theorem Laurent.specialize {A : ℤ[X]} (hA : Laurent K i m A) (hz : 1 < ‖z‖) :
    z^m * (aeval z (cyclotomicClearing K) * (Delta z K).coeff i) = aeval z A := by
  let H := localization hz K
  let R := regularAt z
  let u : R := ⟨intPolynomialMap (𝕜 := ℂ) (X ^ m), polynomial_mem_regularAt _ _⟩
  let v : R := ⟨intPolynomialMap (𝕜 := ℂ) (cyclotomicClearing K),
    polynomial_mem_regularAt _ _⟩
  let w : R := ⟨(Delta (RatFunc.X : RatFunc ℂ) K).coeff i,H.Delta_coeff_mem i⟩
  let a : R := ⟨intPolynomialMap (𝕜 := ℂ) A, polynomial_mem_regularAt _ _⟩
  have he : u * (v * w) = a := Subtype.ext hA
  have heval := congrArg (localEval z) he
  have hw : localEval z w = (Delta z K).coeff i := by
    have hh := Specialization.specialize_Delta_coeff H (localEval z) i
    simpa only [localEval_apply,RatFunc.eval_X] using hh
  rw [map_mul,map_mul,hw] at heval
  simp only [u,v,a,localEval_apply,eval_int] at heval
  rw [map_pow,aeval_X] at heval
  exact heval

theorem Laurent.natural {A : ℤ[X]} (hA : Laurent K i m A) {p : ℕ} (hp : 2 ≤ p) :
    (p:ℚ)^m * ((QZeta3.CK p K:ℚ) * (QZeta3.Delta p K).coeff i) = ((A.eval (p:ℤ):ℤ):ℚ) := by
  have hz : 1 < ‖(p:ℂ)‖ := by rw [Complex.norm_natCast];exact_mod_cast hp
  have he := hA.specialize hz
  have h (B : ℤ[X]) : aeval (p:ℂ) B = ((B.eval (p:ℤ):ℤ):ℂ) := by
    rw [aeval_def,show algebraMap ℤ ℂ = Int.castRingHom ℂ from Subsingleton.elim _ _]
    simpa only [Int.coe_castRingHom,Int.cast_natCast] using
      (Polynomial.eval₂_at_apply (p := B) (Int.castRingHom ℂ) (p:ℤ))
  have hm := congrArg (fun f : ℂ[X] ↦ f.coeff i)
    (Specialization.map_Delta (Rat.castHom ℂ) (p : ℚ) K)
  simp only [Polynomial.coeff_map,Rat.coe_castHom,Rat.cast_natCast,Delta_natCast] at hm
  rw [h,h,cyclotomicClearing_eval,← hm] at he
  apply Rat.cast_injective (α := ℂ)
  push_cast
  exact he

end LambertAlgebraic
