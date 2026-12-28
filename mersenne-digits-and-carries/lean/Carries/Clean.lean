module
public import Carries.Budget

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory Pool
open scoped Classical

def ideal (P K : ℕ) (u : Cut) := (K:ℝ) * digit {v | Hits P v} u

variable {K P X Y : ℕ} {E : Set ℕ} {s : Finset ℕ}

lemma ideal_nat (hp : 0 < P) (K m : ℕ) : ideal P K m = aim P K m := by
  simp only [ideal,digit,Set.mem_ofPred_eq,hits_nat hp,aim]
  split <;> simp

lemma ideal_cyl (P K) : Cyl P (ideal P K) :=
  fun _ _ he => congrArg ((K:ℝ) * ·) (Cyl.digit (A := {u | Hits P u}) (hits_cyl P) he)

structure Cheap (E : Set ℕ) (P K : ℕ) (s : Finset ℕ) : Prop where
  support : ∀ d ∈ s, P ∣ d ∧ P ≤ d
  clean : ∀ d ∈ s, d ∉ E
  stays : s.Nonempty
  ordinary : ∀ X, mean X (fun m => cost (atPos s (m+1))) ≤ (cost K+3)/P
  random : ∫ u, cost (N s u - ideal P K u) ∂μ ≤ 3/P

namespace Pool.Groups
variable (a : Groups K)

lemma adjusted (hg : a.Good Y (1/2)) (hp : 0 < P) (hm : mass (a.removed P E) ≤ 1/P)
    (f : ℕ → ℝ) (X : ℕ) (c : ℝ)
    (h : mean X (fun m => cost (atPos (a.block P) (m+1)-f (m+1))) ≤ c/P) :
    mean X (fun m => cost (atPos (a.keep P E) (m+1)-f (m+1))) ≤ (c+1)/P := by
  have hr : Positive (a.removed P E) :=
    fun _ hd => hp.trans_le (a.support hg.prime (mem_filter.mp hd).1).2.1
  have he (m) : atPos (a.block P) m =
      atPos (a.keep P E) m + atPos (a.removed P E) m := by
    rw [← a.partition P E]; exact sum_union (a.split_disjoint _ _)
  rw [add_div]
  refine le_trans ?_ (add_le_add h ((count_mean hr X).trans hm))
  rw [← mean_add]
  refine mean_mono fun m _ => ?_
  have hb := cost_sub (atPos (a.block P) (m+1)-f (m+1)) (atPos (a.removed P E) (m+1))
  rw [he,sub_right_comm,add_sub_cancel_right] at hb
  rw [he]
  exact hb.trans (add_le_add le_rfl ((cost_abs _).trans_eq (abs_of_nonneg (count_nonneg _ _))))

theorem cheap (hg : a.Good Y (1/2)) (hp : 0 < P) (hm : mass (a.removed P E) ≤ 1/P) :
    Cheap E P K (a.keep P E) := by
  refine ⟨fun _ hd => ⟨(a.support hg.prime (mem_filter.mp hd).1).1,
    (a.support hg.prime (mem_filter.mp hd).1).2.1⟩,fun _ hd => (mem_filter.mp hd).2,
    a.stays hg hp hm,?_,?_⟩
  · intro X
    simpa only [sub_zero,add_assoc,show (2:ℝ)+1 = 3 by norm_num] using
      a.adjusted hg hp hm (fun _ => 0) X (cost K+2) (by simpa using a.bill_normal hg hp X)
  let L := span a.pool*P
  have hl : 0 < L := mul_pos (span_pos hg.prime) hp
  have hs := (a.block_size P).mono (show a.keep P E ⊆ a.block P from filter_subset _ _)
  have hc : Cyl L (fun u => cost (N (a.keep P E) u - ideal P K u)) := by
    intro u v he
    dsimp only
    rw [hs.cyl hl he,ideal_cyl P K (he.mono hl (dvd_mul_left P _))]
  rw [sample_integral hc hl]
  simp only [N_nat (hs.pos hl),ideal_nat hp]
  simpa only [show (2:ℝ)+1 = 3 by norm_num] using
    a.adjusted hg hp hm (aim P K) L 2 (a.bill_random hg hp hl dvd_rfl)

end Pool.Groups

lemma clean_block (K : ℕ) (he : FiniteCount E) (hp : 0 < P) :
    ∃ s, Cheap E P K s := by
  obtain ⟨Y,a,hg,hm⟩ := Groups.prune K he hp
  exact ⟨_,a.cheap hg hp hm⟩

end Carries
