module

public import PrimeWords.Bands

@[expose] public section
noncomputable section
namespace PrimeWords
open Finset

namespace Example
open Filter Topology
open scoped Classical

def weights (m : ℕ) : ℤ :=
  if h : m ∈ E then (-1)^(Classical.choose (show ∃ i, m ∈ products i from h)) else 0

theorem alternate {i m : ℕ} (h : m ∈ products i) : weights m = (-1)^i := by
  have hm : m ∈ E := ⟨i,h⟩
  rw [weights,dite_eq_left hm]
  congr 1
  let g : ∃ j, m ∈ products j := hm
  obtain ⟨p,hp,q,hq,he⟩ := product_iff.mp (Classical.choose_spec g)
  obtain ⟨u,hu,v,hv,hf⟩ := product_iff.mp h
  exact (same hp hq hu hv (he.trans hf.symm)).1

theorem active : Function.support weights = E := by
  ext m
  rw [Function.mem_support]
  by_cases h : m ∈ E
  · obtain ⟨i,hi⟩ := h
    exact iff_of_true (by rw [alternate hi];simp) ⟨i,hi⟩
  · simp [weights,h]

theorem order {m : ℕ} (h : m ∈ E) :
    (1 < m ∧ ¬m.Prime) ∧ m.primeFactorsList.length = 2 := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨p,hp,q,hq,rfl⟩ := product_iff.mp hi
  exact pair_shape (member hp).2.2 (member hq).2.2

theorem later {m i : ℕ} (h : m ∈ products i) : i < m := by
  obtain ⟨p,hp,q,hq,rfl⟩ := product_iff.mp h
  have := index_lt hp
  exact lt_of_lt_of_le (by omega : i < p) (Nat.le_mul_of_pos_right _ (member hq).2.2.pos)

theorem many : E.Infinite := by
  apply Set.infinite_iff_exists_gt.mpr
  intro i
  obtain ⟨p,hp⟩ := nonempty (2*i)
  obtain ⟨q,hq⟩ := nonempty (2*i+1)
  have hm := product_iff.mpr ⟨p,hp,q,hq,rfl⟩
  exact ⟨_,⟨i,hm⟩,later hm⟩

theorem sparse : Sparse weights 2 1 := by
  have mem (m) (hm : weights m ≠ 0) : m ∈ E := by rwa [← active]
  refine ⟨fun _ hm => (order (mem _ hm)).1,fun _ hm => (order (mem _ hm)).2.le,?_,?_⟩
  · intro m
    by_cases h : weights m = 0
    · simp [h]
    obtain ⟨i,hi⟩ := mem _ h
    rw [alternate hi,abs_pow]
    simp
  intro r pr
  apply ((range r).biUnion products).finite_toSet.subset
  intro m hm
  obtain ⟨i,hi⟩ := mem _ hm.2
  refine mem_biUnion.mpr ⟨i,mem_range.mpr ?_,hi⟩
  obtain ⟨p,hp,q,hq,rfl⟩ := product_iff.mp hi
  rcases pr.dvd_mul.mp hm.1 with h|h
  · have := (Nat.prime_dvd_prime_iff_eq pr (member hp).2.2).mp h
    have := index_lt hp
    omega
  · have := (Nat.prime_dvd_prime_iff_eq pr (member hq).2.2).mp h
    have := index_lt hq
    omega

theorem family_mass (i : ℕ) : 1 ≤ ∑ n ∈ products i, 1/(n:ℝ) := by
  have inj : Set.InjOn (fun x : ℕ × ℕ => x.1*x.2) (pairs i) := by
    rintro ⟨p,q⟩ hpq ⟨u,v⟩ huv he
    obtain ⟨hp,hq⟩ := mem_product.mp hpq
    obtain ⟨hu,hv⟩ := mem_product.mp huv
    have hh := same (i:=i) (j:=i) hp hq hu hv he
    exact Prod.ext hh.2.1 hh.2.2
  have hh := one_le_mul_of_one_le_of_one_le (mass (2*i)) (mass (2*i+1))
  rw [sum_mul_sum] at hh
  rw [products,sum_image inj,pairs,sum_product]
  simpa only [Nat.cast_mul,one_div,mul_inv] using hh

theorem divergent : ¬Summable (E.indicator fun m => (1:ℝ)/m) := by
  intro hs
  obtain ⟨S,hS⟩ := summable_iff_vanishing.mp hs
    (Set.Iio 1) (Iio_mem_nhds (by norm_num : (0:ℝ) < 1))
  let i := S.sup id
  have dj : Disjoint (products i) S := disjoint_left.mpr fun m hm he =>
    (later hm).not_ge (le_sup (f:=id) he)
  have he : (∑ m ∈ products i, E.indicator (fun n => (1:ℝ)/n) m) < 1 := hS _ dj
  have eq (m) (hm : m ∈ products i) : E.indicator (fun n => (1:ℝ)/n) m = 1/(m:ℝ) :=
    Set.indicator_of_mem (show m ∈ E from ⟨i,hm⟩) (fun n => (1:ℝ)/n)
  rw [sum_congr rfl eq] at he
  exact (family_mass i).not_gt he

theorem with_family {α : Type} {χ : ℕ → Option α} {b : ℕ}
    (hb : 2 ≤ b) (hc : Rich χ) :
    LinearIndependent ℚ (fun o : Option (List α) =>
      o.casesOn' (lambert b weights) (family χ b)) :=
  adjoin hb hc sparse (by rw [active];exact many)

end Example

end PrimeWords
