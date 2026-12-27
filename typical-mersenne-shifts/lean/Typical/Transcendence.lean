module
public import Typical.Identity

@[expose] public section

noncomputable section
namespace Typical
open Filter Topology Finset

open Polynomial

lemma no_identity {A : Bits} {P : Eqn} {t : ℝ} (ht : t < 2) (ha : endless A)
    (hp : P ≠ 0) (h : ∀ᶠ x in 𝓝 t, equation P (x,value x A) = 0) : False := by
  let p := P.leadingCoeff.map (algebraMap ℚ ℂ)
  have hn : p ≠ 0 := Polynomial.map_ne_zero (leadingCoeff_ne_zero.mpr hp)
  have b : {n | p.IsRoot (pole n)}.Finite :=
    (Polynomial.finite_setOfPred_isRoot hn).preimage distinct.injOn
  obtain ⟨m,hm⟩ := b.bddAbove
  obtain ⟨n,hk,hA⟩ := ha (m+1)
  have he : Tendsto (fun z => (pole n-z)^P.natDegree * expr A P z) (𝓝[≠] (pole n))
      (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [plane_near n] with z hz
    rw [identity ht h z hz,mul_zero]
  have e : p.IsRoot (pole n) := by
    unfold p
    rw [IsRoot.def,eval_map,← aeval_def]
    exact tendsto_nhds_unique (pole_top_limit hA P) he
  exact Nat.not_succ_le_self m (hk.trans (hm (show n ∈ {n | p.IsRoot (pole n)} from e)))

lemma finite_contact {f : ℝ → ℝ} {t : ℝ} (hf : AnalyticAt ℝ f t) (he : f t = 0)
    (hne : ¬ ∀ᶠ x in 𝓝 t, f x = 0) :
    ∃ j : ℕ, iteratedDeriv j f t = 0 ∧ deriv (iteratedDeriv j f) t ≠ 0 := by
  have hn := mt analyticOrderAt_eq_top.mp hne
  obtain ⟨n,ho⟩ := ENat.ne_top_iff_exists.mp hn
  obtain ⟨k,hk⟩ := (analyticOrderAt_eq_nat_iff_iteratedDeriv_eq_zero hf).mp ho.symm
  cases n with
  | zero => simp [he] at hk
  | succ j => exact ⟨j,k j (by omega),by rwa [iteratedDeriv_succ] at hk⟩

end Typical
