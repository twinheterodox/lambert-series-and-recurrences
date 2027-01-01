module
public import NormalLambert.Average

@[expose] public section
namespace NormalLambert
open Finset
open scoped Classical
noncomputable section

variable {N M k A D : ℕ} {U : Finset ℕ} {s : ℕ → List ℕ} {F : ℕ → Test}

def affected (U : Finset ℕ) (F : ℕ → Test) (u : ℕ) :=
  U.filter fun n => ¬ Stable u (F n)

def deviation (k : ℕ) (U : Finset ℕ) (s : ℕ → List ℕ) (F : ℕ → Test) (c : Row) :=
  ∑ n ∈ U, centred k (s n) (F n) c

lemma second_moment (hk : 2 ≤ k) (hn : U.card ≤ N)
    (hb : ∀ i ∈ U, ∀ c, |F i c| ≤ 1)
    (ha : ∀ i ∈ U, (s i).length ≤ A)
    (hc : ∀ i ∈ U, ∀ u ∈ s i, 1 ≤ u ∧ u ≤ M ∧ (affected U F u).card ≤ D) :
    ∑ c ∈ words k M, deviation k U s F c ^ 2 ≤
      (N:ℝ) * (A * D * ((words k M).card * (4:ℝ))) := by
  let R := fun i => centred k (s i) (F i)
  let W := words k M
  have pair (i : ℕ) (hi : i ∈ U) :
      ∑ j ∈ U, ∑ c ∈ W, R i c * R j c ≤ (A:ℝ) * D * (W.card * (4:ℝ)) := by
    let V := (s i).toFinset.biUnion (affected U F)
    have hv : V ⊆ U := by
      intro j hj
      obtain ⟨u,_,hu⟩ := mem_biUnion.mp hj
      exact (mem_filter.mp hu).1
    have hvd : V.card ≤ A*D := by
      apply card_biUnion_le.trans
      refine (sum_le_sum (g:=fun _ => D) fun u hu =>
        (hc i hi u (List.mem_toFinset.mp hu)).2.2).trans ?_
      rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ ((List.toFinset_card_le _).trans (ha i hi))
    rw [← sum_subset hv (f:=fun j => ∑ c ∈ W, R i c * R j c) (by
      intro j hj hjv
      apply orthogonal hk (fun u hu => ⟨(hc i hi u hu).1,(hc i hi u hu).2.1⟩)
      intro u hu
      apply Stable.center
      by_contra e
      exact hjv (mem_biUnion.mpr ⟨u,List.mem_toFinset.mpr hu,mem_filter.mpr ⟨hj,e⟩⟩))]
    refine (sum_le_sum (g:=fun _ => (W.card:ℝ)*4) fun j hj => ?_).trans ?_
    · have h : ∀ c ∈ W, R i c * R j c ≤ 4 := by
        intro c _
        apply (le_abs_self _).trans
        rw [abs_mul]
        exact (mul_le_mul (centre_bound hk (hb i hi) _ c)
          (centre_bound hk (hb j (hv hj)) _ c) (abs_nonneg _) (by norm_num)).trans (by norm_num)
      simpa only [sum_const,nsmul_eq_mul] using sum_le_sum h
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hvd) (by positivity)
  have he : ∑ c ∈ W, deviation k U s F c ^ 2 =
      ∑ i ∈ U, ∑ j ∈ U, ∑ c ∈ W, R i c * R j c := by
    simp only [deviation,sq,sum_mul_sum]
    rw [sum_comm]
    exact sum_congr rfl (fun i _ => sum_comm)
  rw [he]
  apply (sum_le_sum pair).trans
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)

def outliers (k M : ℕ) (U : Finset ℕ) (s : ℕ → List ℕ) (F : ℕ → Test) (y : ℝ) :=
  (words k M).filter fun c => y ≤ |deviation k U s F c|

lemma outlier_cost (k M : ℕ) (U : Finset ℕ) (s : ℕ → List ℕ) (F : ℕ → Test)
    {y : ℝ} (hy : 0 ≤ y) :
    (outliers k M U s F y).card * y^2 ≤ ∑ c ∈ words k M, deviation k U s F c ^ 2 := by
  rw [← nsmul_eq_mul,← sum_const]
  refine (sum_le_sum (s:=outliers k M U s F y) (g:=fun c => deviation k U s F c ^ 2)
    fun c hc => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _))
  simpa using pow_le_pow_left₀ hy (mem_filter.mp hc).2 2

end
end NormalLambert
