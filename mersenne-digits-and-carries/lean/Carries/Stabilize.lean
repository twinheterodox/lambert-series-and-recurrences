module
public import Carries.Family

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory Pool
open scoped Classical
variable {P d : ℕ} {u : Cut}

lemma Hits.of_dvd (hh : Hits d u) (hp : 0 < P) (h : P ∣ d) : Hits P u := by
  obtain ⟨hd,he⟩ := hh
  exact ⟨hp,by rw [← compatible hp hd h u,he,map_zero]⟩

lemma F_fin (s : Finset ℕ) (u) : (F (s:Set ℕ) u : ℝ) = N s u := by
  have he : divisors ↑s u = (↑{d ∈ s | Hits d u} : Set ℕ) := by ext; simp [divisors]
  rw [F,he,Set.ncard_coe_finset,N_select]

namespace Family
variable {Z : Cut → Phase} {E : Set ℕ} (a : Family Z E)

lemma sparse : ∀ᵐ u ∂μ, ∀ᶠ i in atTop, ¬ Hits (a.P i) u := by
  let b (i) := digit {u | Hits (a.P i) u}
  have hs : Summable fun i => ∫ u, b i u ∂μ := by
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => (digit_bound _ _).1)
      (fun i => ?_) q_tail.summable
    unfold b; rw [integral_digit (hits_meas _),hits_prob (a.layer i).pos]
    exact period_small (a.layer i).scale
  have ht := (sum_charges (a := b) (fun _ _ => (digit_bound _ _).1)
    (fun i => integrable_digit (hits_meas _)) hs).1
  filter_upwards [ht] with u hu
  filter_upwards [hu.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one)] with i hi hh
  simp [b,digit,hh] at hi

lemma stable : ∀ᵐ u ∂μ, ∀ᶠ i in atTop, divisors a.A u = divisors ↑(a.S i) u := by
  filter_upwards [a.sparse] with u hu
  obtain ⟨k,hk⟩ := eventually_atTop.mp hu
  filter_upwards [eventually_ge_atTop k] with i hik
  have hi := fun n (h : i ≤ n) => hk n (hik.trans h)
  ext d
  constructor
  · rintro ⟨hd,hh⟩
    obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hd
    change d ∈ a.S n at hn
    refine ⟨?_,hh⟩
    change d ∈ a.S i
    induction n with
    | zero => simp [a.init] at hn
    | succ n ih =>
      by_cases h : n < i
      · exact a.tower.grow h hn
      rw [a.step,mem_union] at hn
      exact hn.elim ih (fun ht => False.elim ((hi n (le_of_not_gt h))
        (hh.of_dvd (a.layer n).pos ((a.layer n).support _ ht).1)))
  · exact fun h => ⟨in_union a.S i h.1,h.2⟩

theorem finite : FiniteCount a.A := by
  filter_upwards [a.stable] with u hu
  obtain ⟨i,hi⟩ := hu.exists
  rw [hi]; exact (a.S i).finite_toSet.subset fun _ hd => hd.1

theorem fixed : ∀ᵐ u ∂μ, ∀ᶠ i in atTop, N (a.S i) u = F a.A u := by
  filter_upwards [a.stable] with u hu
  filter_upwards [hu] with i hi
  rw [← F_fin,F,← hi]; rfl

end Family

end Carries
