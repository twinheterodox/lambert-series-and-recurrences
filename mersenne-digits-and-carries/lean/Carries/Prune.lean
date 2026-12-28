module
public import Carries.Moments

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory Real
open scoped Classical
namespace Pool.Groups
variable {K P Y : ℕ} {E : Set ℕ} (a : Groups K)

def removed (P) (E : Set ℕ) := (a.block P).filter (· ∈ E)
def keep (P) (E : Set ℕ) := (a.block P).filter (· ∉ E)

lemma partition (P E) : a.keep P E ∪ a.removed P E = a.block P := by
  ext d; simp [keep,removed]; tauto
lemma split_disjoint (P E) : Disjoint (a.keep P E) (a.removed P E) :=
  disjoint_left.mpr fun _ hd he => (mem_filter.mp hd).2 (mem_filter.mp he).2

lemma stays (ha : a.Good Y (1/2)) (hp : 0 < P)
    (hm : mass (a.removed P E) ≤ 1/P) : (a.keep P E).Nonempty := by
  apply mass_nonempty
  have he := (div_le_div_of_nonneg_right ha.lower (Nat.cast_nonneg P)).trans (a.mass_lower hp)
  have he' : mass (a.block P) = mass (a.keep P E) + mass (a.removed P E) := by
    rw [← a.partition P E]; exact sum_union (a.split_disjoint _ _)
  have ht : 1/(P:ℝ) < 2/P := div_lt_div_of_pos_right (by norm_num) (by positivity)
  linarith

lemma remove_late (ha : a.Good Y (1/2)) (hp : 0 < P) :
    ∀ d ∈ a.removed P E, d ∈ E ∧ Y < d := by
  intro d hd
  obtain ⟨hb,hE⟩ := mem_filter.mp hd
  obtain ⟨_,hl,p,hp',he⟩ := a.support ha.prime hb
  exact ⟨hE,(ha.above p hp').trans_le ((Nat.le_mul_of_pos_left _ hp).trans
    (Nat.le_of_dvd (hp.trans_le hl) he))⟩

theorem prune (K : ℕ) (he : FiniteCount E) (hp : 0 < P) :
    ∃ (Y : ℕ) (a : Groups K), a.Good Y (1/2) ∧ mass (a.removed P E) ≤ 1/P := by
  obtain ⟨B,hB⟩ := pool_exists K (show (0:ℝ) < 1/2 by norm_num)
  let A := 2*exp (3*B)
  have ha : 0 < A := by unfold A; positivity
  obtain ⟨Y,hy⟩ := (he.small.eventually (gt_mem_nhds
    (show (0:ℝ) < 1/(2*P)/A by positivity))).exists
  obtain ⟨a,hg,hm⟩ := hB Y
  have hs : Positive (a.removed P E) :=
    fun _ hd => hp.trans_le (a.support hg.prime (mem_filter.mp hd).1).2.1
  have hm' : (∫ u, N (a.removed P E) u ^ 2 ∂μ) ≤ exp (3*B)/P :=
    (a.second hg.prime hp (filter_subset _ _)).trans
      (div_le_div_of_nonneg_right (exp_le_exp.mpr (by linarith)) (by positivity))
  refine ⟨Y,a,hg,(prune_bound (a.remove_late hg hp) hs ha).trans ?_⟩
  have hy' : A * μ.real (late E Y) ≤ 1/(2*P) :=
    (mul_comm _ _).le.trans ((le_div_iff₀ ha).mp hy.le)
  apply (add_le_add hy' (div_le_div_of_nonneg_right hm' ha.le)).trans_eq
  unfold A
  field_simp
  ring

end Pool.Groups

end Carries
