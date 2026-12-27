module
public import Typical.Basic

@[expose] public section

noncomputable section
namespace Typical
open Filter Topology Finset

open Polynomial
open scoped IntermediateField.algebraAdjoinAdjoin

abbrev Eqn := Polynomial (Polynomial ℚ)
def spec (P : Eqn) (t : ℝ) := P.map (aeval t).toRingHom
def equation (P : Eqn) (z : ℝ × ℝ) := (spec P z.1).eval z.2

lemma relation {t x : ℝ} (h : IsAlgebraic (fieldAt t) x) :
    ∃ P, spec P t ≠ 0 ∧ equation P (t,x) = 0 := by
  let R := Algebra.adjoin ℚ ({t} : Set ℝ)
  have hx := (IsFractionRing.isAlgebraic_iff R (IntermediateField.adjoin ℚ {t}) ℝ).mpr h
  obtain ⟨p,hp,hx⟩ := hx
  let e : Polynomial ℚ →+* R :=
    (aeval t : Polynomial ℚ →ₐ[ℚ] ℝ).toRingHom.codRestrict R fun a =>
      aeval_mem_adjoin_singleton ℚ (p:=a) t
  have he : Function.Surjective e := by
    intro r
    obtain ⟨a,ha⟩ := Algebra.adjoin_eq_exists_aeval ℚ t r
    exact ⟨a,Subtype.ext ha⟩
  obtain ⟨P,rfl⟩ := Polynomial.map_surjective _ he p
  have a : spec P t = (P.map e).map (algebraMap R ℝ) := by
    rw [Polynomial.map_map]
    rfl
  refine ⟨P,?_,?_⟩
  · rw [a]
    exact (Polynomial.map_injective (algebraMap R ℝ) (show Function.Injective
      (algebraMap R ℝ) from fun _ _ h => Subtype.ext h)).ne hp |>.trans_eq (Polynomial.map_zero _)
  · change (spec P t).eval x = 0
    rw [a,eval_map,← aeval_def]
    exact hx

lemma simple_relation {t x : ℝ} (h : IsAlgebraic (fieldAt t) x) :
    ∃ P, equation P (t,x) = 0 ∧ (derivative (spec P t)).eval x ≠ 0 := by
  obtain ⟨P,hp,hx⟩ := relation h
  suffices ∀ n, ∀ Q : Eqn, (spec Q t).natDegree = n → spec Q t ≠ 0 →
      (spec Q t).eval x = 0 →
      ∃ R, equation R (t,x) = 0 ∧ (derivative (spec R t)).eval x ≠ 0 from
    this _ P rfl hp hx
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rintro Q rfl hq he
    by_cases hk : (derivative (spec Q t)).eval x = 0
    · have hn : derivative (spec Q t) ≠ 0 := by
        intro hz
        have a := eq_C_of_derivative_eq_zero hz
        rw [a,eval_C] at he
        exact hq (a.trans (by rw [he,map_zero]))
      have hd := natDegree_derivative_lt (mt derivative_eq_zero.mpr hn)
      have e : spec (derivative Q) t = derivative (spec Q t) :=
        (derivative_map _ _).symm
      rw [← e] at hd hn hk
      exact ih _ hd _ rfl hn hk
    · exact ⟨Q,he,hk⟩

end Typical
