module
public import Patterns.Deviations

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

namespace Prism
open E257.Box Real
open scoped Classical

variable {σ : Type*} [Fintype σ] {h : σ → ℕ} {u c : ℝ}

theorem quantiles (hh : ∀ i, 0 < h i) (I : Finset ℕ) (a : ℕ → σ → ℕ)
    (hm : Monotone a) (hu : 0 < u) (hu' : u ≤ 1)
    (hv : ∀ r ∈ I, ∑ i, freq (a r i) (h i)*(1-freq (a r i) (h i)) ≤ 2*c) :
    ∃ D : Finset (σ → ℤ), (D.card:ℝ) ≤ (samples h).card *
      (4*(Fintype.card σ+1:ℝ)*exp (-(2*u^2*c))) ∧
      ∀ x ∈ samples h, x ∉ D → ∀ r ∈ I, |diff h (a r) x| ≤ 4*u*c+1 := by
  let B r := (samples h).filter fun x => 4*u*c < |diff h (a r) x|
  let μ (r : ℕ) := mean h (a r)
  let lo r := ⌊μ r⌋₊
  let J := I.image lo
  have hμ (r) : 0 ≤ μ r ∧ μ r ≤ Fintype.card σ := by
    refine ⟨sum_nonneg (fun i _ => (between _ _ (hh i)).1),?_⟩
    simpa [μ,mean] using sum_le_sum (s := (univ:Finset σ)) (fun i _ => (between (a r i) _ (hh i)).2)
  have hj : J.card ≤ Fintype.card σ+1 := by
    refine le_trans (card_le_card (t:=range (Fintype.card σ+1)) ?_) (card_range _).le
    intro n hn
    obtain ⟨r,_,rfl⟩ := mem_image.mp hn
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.floor_le_of_le (hμ r).2))
  have good (j : ℕ) (hj : j ∈ J) :
      ∃ T : Finset (σ → ℤ), (T.card:ℝ) ≤ 2*((samples h).card * (2 * exp (-(2*u^2*c)))) ∧
        ∀ x ∈ samples h, x ∉ T → ∀ r ∈ I, lo r = j → |diff h (a r) x| ≤ 4*u*c+1 := by
    let U := I.filter (fun r => lo r = j)
    have hn : U.Nonempty := by
      obtain ⟨r,hr,he⟩ := mem_image.mp hj
      exact ⟨r,mem_filter.mpr ⟨hr,he⟩⟩
    let l := U.min' hn
    let t := U.max' hn
    obtain ⟨hl,hle⟩ := mem_filter.mp (min'_mem U hn)
    obtain ⟨ht,hte⟩ := mem_filter.mp (max'_mem U hn)
    refine ⟨B l ∪ B t,?_,?_⟩
    · have hp (r) (hr : r ∈ I) : ((B r).card:ℝ) ≤ _ := prob h (a r) hh hu hu' (hv r hr)
      refine le_trans (Nat.cast_le.mpr (card_union_le _ _)) ?_
      push_cast
      linarith [hp l hl,hp t ht]
    intro x hx he r hr hj'
    have hmem : r ∈ U := mem_filter.mpr ⟨hr,hj'⟩
    have mono : Monotone (fun n => tally (a n) x) := by
      intro i j hij
      apply sum_le_sum
      intro y _
      have : a i y ≤ a j y := hm hij y
      unfold bit
      split_ifs <;> norm_num; omega
    have hdiff (i) (hi : x ∉ B i) : |tally (a i) x - μ i| ≤ 4*u*c :=
      le_of_not_gt fun hgt => hi (mem_filter.mpr ⟨hx,hgt⟩)
    have l1 := (abs_le.mp (hdiff l (fun h => he (mem_union_left _ h)))).1
    have t1 := (abs_le.mp (hdiff t (fun h => he (mem_union_right _ h)))).2
    have hclose (i) (hi : lo i = j) : (j:ℝ) ≤ μ i ∧ μ i < (j:ℝ)+1 :=
      hi ▸ ⟨Nat.floor_le (hμ i).1,Nat.lt_floor_add_one _⟩
    have vl : tally (a l) x ≤ tally (a r) x := mono (min'_le _ _ hmem)
    have vt : tally (a r) x ≤ tally (a t) x := mono (le_max' _ _ hmem)
    change |tally (a r) x - μ r| ≤ _
    rw [abs_le]
    constructor <;> linarith [hclose l hle,hclose t hte,hclose r hj']
  choose! T hT he using good
  refine ⟨J.biUnion T,?_,fun x hx hn r hr => he _ (mem_image_of_mem lo hr) x hx
    (fun hm => hn (mem_biUnion.mpr ⟨_,mem_image_of_mem lo hr,hm⟩)) r hr rfl⟩
  refine le_trans (Nat.cast_le.mpr card_biUnion_le) ?_
  rw [Nat.cast_sum]
  refine le_trans (sum_le_sum hT) ?_
  rw [sum_const,nsmul_eq_mul]
  have hp : (J.card:ℝ) ≤ Fintype.card σ+1 := by exact_mod_cast hj
  refine (mul_le_mul_of_nonneg_right hp (by positivity)).trans_eq ?_
  ring

end Prism

end Patterns
