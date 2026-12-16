module

public import CoprimeSums.Columns

@[expose] public section
noncomputable section
namespace CoprimeSums
open Finset

open scoped Classical
namespace Table
variable {F : Type} [Field F] {σ : F →+* ℂ} {α : F} {S : Set ℕ} {q : ℕ} {c : ℕ → ℕ → F}

theorem fold (h : Base σ α) (hq : 0 < q) {n : ℕ} (hn : 0 < n)
    {y : ℂ} (hs : HasSum (fun i : ℕ => σ (c n ((1+i)%q))*(σ α)⁻¹^(n*(1+i))) y) :
    y = σ (block α q n (c n)) := by
  have he := (hasSum_nat_add_iff' q).mpr hs
  have same : (fun i : ℕ => σ (c n ((1+(i+q))%q))*(σ α)⁻¹^(n*(1+(i+q)))) =
      (fun i : ℕ => σ (c n ((1+i)%q))*(σ α)⁻¹^(n*(1+i)) * (σ α)⁻¹^(n*q)) := by
    funext i
    rw [←add_assoc,Nat.add_mod_right,mul_add n (1+i),pow_add,mul_assoc]
  rw [same] at he
  have ht := he.unique (hs.mul_right ((σ α)⁻¹^(n*q)))
  have hnq := pow_lt_one₀ (norm_nonneg _) h.inv (Nat.mul_pos hn hq).ne'
  have hne : 1-(σ α)⁻¹^(n*q) ≠ 0 := by
    intro hzero
    rw [←norm_pow,←sub_eq_zero.mp hzero,norm_one] at hnq
    exact lt_irrefl _ hnq
  unfold block
  rw [map_div₀,map_sub,map_one,map_pow,map_inv₀,eq_div_iff hne,←Ico_add_one_right_eq_Icc,
    sum_Ico_eq_sum_range,Nat.add_sub_cancel,map_sum]
  simp only [map_mul,map_pow,map_inv₀]
  linear_combination ht

theorem row (h : Base σ α) (hq : 0 < q) (hc : (Set.range c).Finite)
    (hp : ∀ n ∈ S, 0 < n) (n : ℕ) :
    (∑' k, entry σ α S q c k n) = lambert σ α S q c n := by
  unfold lambert
  split
  next hn =>
    have hpos := hp n hn
    let f (i : ℕ) := n*(1+i)
    have hi : Function.Injective f := fun i j e => Nat.add_left_cancel (Nat.mul_left_cancel hpos e)
    have h0 (k : ℕ) (hk : k ∉ Set.range f) : entry σ α S q c k n = 0 := by
      unfold entry
      refine ite_eq_right fun hd => ?_
      obtain ⟨hkn,_,hdiv⟩ := mem_filter.mp hd
      obtain ⟨j,rfl⟩ := hdiv
      have hj : j ≠ 0 := by intro he; simp [he] at hkn
      exact hk ⟨j-1,by unfold f; rw [show 1+(j-1) = j by omega]⟩
    have hs := (absolute h hq hc S).prod_symm.prod_factor n
    have ht : HasSum ((fun k => entry σ α S q c k n) ∘ f) (∑' k, entry σ α S q c k n) :=
      (hi.hasSum_iff h0).mpr hs.hasSum
    apply fold (c := c) h hq hpos
    refine ht.congr_fun fun i => ?_
    have hd : n ∈ divs S (n*(1+i)) := (mem_divs (by positivity)).mpr ⟨hn,dvd_mul_right ..⟩
    simp only [Function.comp_apply,entry,f,ite_eq_left hd,Nat.mul_div_cancel_left _ hpos]
  next hn =>
    have hv (k : ℕ) : entry σ α S q c k n = 0 := ite_eq_right fun hd => hn (mem_filter.mp hd).2.1
    simp [hv]

theorem change_order (h : Base σ α) (hq : 0 < q) (hc : (Set.range c).Finite)
    (hp : ∀ n ∈ S, 0 < n) :
    Summable (lambert σ α S q c) ∧
    HasSum (fun k => σ (∑ n ∈ divs S k, c n (k/n%q)) * (σ α)⁻¹^k)
      (∑' n, lambert σ α S q c n) := by
  have hs := absolute h hq hc S
  have hrow := row h hq hc hp
  constructor
  · exact hs.prod_symm.prod.congr hrow
  · have hval : (∑' n, lambert σ α S q c n) = ∑' k, ∑' n, entry σ α S q c k n :=
      (tsum_congr hrow).symm.trans (Summable.tsum_comm (f := entry σ α S q c) hs)
    rw [hval]
    exact hs.prod.hasSum.congr_fun (fun k => (column σ α S q c k).symm)

end Table
end CoprimeSums
