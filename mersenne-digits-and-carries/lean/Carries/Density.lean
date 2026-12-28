module
public import Carries.Definitions
public import Carries.Witness

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory
open scoped Classical

lemma density_one_of_cyl {E : ℕ → Set Cut} {P : ℕ → Prop}
    (he : ∀ n, Cyl n.factorial (· ∈ E n))
    (ht : Tendsto (fun n => μ.real (E n)) atTop (𝓝 1))
    (hp : ∀ n m : ℕ, 0 < m → (m:Cut) ∈ E n → P m) : DensityOne P := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := (ht.eventually (lt_mem_nhds (show 1-ε < 1 by linarith))).exists
  have hh := (he n).digit.average (Nat.factorial_pos _)
  rw [integral_digit ((he n).measurableSet (Nat.factorial_pos _))] at hh
  filter_upwards [eventually_gt_atTop 0,hh.eventually (lt_mem_nhds hn)] with X hx h
  have ha : cuts (digit (E n)) X ≤ freq X (fun m => P (m+1)) := by
    apply mean_mono
    intro m _
    by_cases hm : (↑(m+1:ℕ):Cut) ∈ E n
    · rw [digit,ite_eq_left hm,ite_eq_left (hp n _ (Nat.succ_pos _) hm)]
    simp only [digit,ite_eq_right hm]; split <;> norm_num
  have hb : freq X (fun m => P (m+1)) ≤ 1 := by
    apply le_trans _ (mean_const hx 1).le
    apply mean_mono
    intro m _
    split <;> norm_num
  rw [Real.dist_eq,abs_lt]
  change 1-ε < cuts (digit (E n)) X at h
  constructor <;> linarith

theorem huge_of_not_moderate {A : Set ℕ} (hk : KMY) (ha : ¬ Moderate A) : Huge A := by
  intro c C _ _ J k _
  obtain ⟨d,hd,hb⟩ := exponential_bound c C
  apply density_one_of_cyl (evidence_cyl A d J k) (evidence_limit hk ha hd J k)
  rintro n m hm ⟨s,hs,he⟩
  refine ⟨s,hs,?_⟩
  intro j hj
  obtain ⟨h,_,hv⟩ := he j hj
  rw [← Nat.cast_add] at hv
  have ht := hv.trans_le (number_le_count A n (Nat.add_pos_left hm j))
  exact ⟨h,(hb j (by omega)).trans_lt (by exact_mod_cast ht)⟩

end Carries
