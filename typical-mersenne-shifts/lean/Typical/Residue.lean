module
public import Typical.Poles

@[expose] public section

noncomputable section
namespace Typical
open Filter Topology Finset

lemma plane_near (n : ℕ) : ∀ᶠ z in 𝓝[≠] (pole n), z ∈ plane := by
  obtain ⟨k,hk⟩ := disk_cover (pole n)
  have x (i : ℕ) : ∀ᶠ z in 𝓝[≠] (pole n), pole i ≠ z := by
    by_cases hi : pole i = pole n
    · rw [hi]
      exact Eventually.mono self_mem_nhdsWithin fun _ h => Ne.symm h
    · exact (eventually_ne_nhds (Ne.symm hi)).filter_mono nhdsWithin_le_nhds |>.mono
        fun _ h => h.symm
  filter_upwards [((range k).finite_toSet.eventually_all.mpr (fun i _ => x i)),
    mem_nhdsWithin_of_mem_nhds (Metric.isOpen_ball.mem_nhds hk)] with z hz he
  rintro ⟨i,hi⟩
  by_cases a : i < k
  · exact hz i (mem_range.mpr a) hi
  · exact pole_away (n:=k) he (le_of_not_gt a) (sub_eq_zero.mpr hi)

lemma singular (n : ℕ) :
    Tendsto (fun z : ℂ => pole n - z) (𝓝[≠] (pole n)) (𝓝 0) := by
  simpa using (tendsto_const_nhds (x:=pole n)).sub
    (show Tendsto id (𝓝[≠] (pole n)) (𝓝 (pole n)) from nhdsWithin_le_nhds)

lemma term_limit {A : Bits} {n : ℕ} (ha : A n = true) (i : ℕ) :
    Tendsto (fun z : ℂ => (pole n-z) * term A i z) (𝓝[≠] (pole n))
      (𝓝 (if i=n then 1 else 0)) := by
  by_cases hi : i = n
  · subst i
    simp only [↓reduceIte]
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with z hz
    have a : pole n - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
    simp [term,ha,a]
  have h : ContinuousAt (term A i) (pole n) := by
    unfold term
    split
    · exact continuousAt_const.div (continuousAt_const.sub continuousAt_id)
        (sub_ne_zero.mpr (distinct.ne hi))
    · exact continuousAt_const
  simpa [hi] using (singular n).mul (h.continuousWithinAt (s:={pole n}ᶜ))

lemma pole_limit {A : Bits} {n : ℕ} (ha : A n = true) :
    Tendsto (fun z => (pole n-z) * series A z) (𝓝[≠] (pole n)) (𝓝 1) := by
  obtain ⟨k,hk⟩ := disk_cover (pole n)
  have a : n < k := by
    by_contra! h
    exact pole_away hk h (sub_self _)
  have b := tendsto_finsetSum (range k) (fun i _ => term_limit ha i)
  have c := (analytic_rest A k _ hk).continuousAt
  have e := b.add ((singular n).mul (c.continuousWithinAt (s:={pole n}ᶜ)))
  simpa only [funext (split_series A k),mul_add,mul_sum,zero_mul,add_zero,
    sum_ite_eq',mem_range,a,↓reduceIte] using e

end Typical
