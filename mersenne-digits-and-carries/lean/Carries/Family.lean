module
public import Carries.Layer

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory Pool
open scoped Classical
variable {Z : Cut → Phase} {E : Set ℕ}

structure Family (Z : Cut → Phase) (E : Set ℕ) where
  S : ℕ → Finset ℕ
  T : ℕ → Finset ℕ
  P : ℕ → ℕ
  init : S 0 = ∅
  positive : ∀ i, Positive (S i)
  step : ∀ i, S (i+1) = S i ∪ T i
  layer : ∀ i, Layer Z E i (S i) (T i) (P i)

theorem family_exists (hz : Factor Z) (he : FiniteCount E) : Nonempty (Family Z E) := by
  let H := {s : Finset ℕ // Positive s}
  have hn (i : ℕ) (b : H) :
      ∃ c : H, ∃ t P, c.val = b.val ∪ t ∧ Layer Z E i b.val t P := by
    obtain ⟨t,P,h⟩ := build_layer hz he b.property i
    exact ⟨⟨_,b.property.union h.positive⟩,t,P,rfl,h⟩
  choose next hnext using hn
  let S : ℕ → H := Nat.rec ⟨∅,by simp [Positive]⟩ next
  have hu (i) : ∃ t P, (S (i+1)).val = (S i).val ∪ t ∧ Layer Z E i (S i).val t P :=
    hnext i (S i)
  choose T P h using hu
  exact ⟨⟨fun i => (S i).val,T,P,rfl,fun i => (S i).property,fun i => (h i).1,fun i => (h i).2⟩⟩

namespace Family
variable (a : Family Z E)

def A := unionOf a.S
def budget (i : ℕ) := gap (phase (a.S i)) Z + 6*q (i+1)

theorem strict : StrictMono a.P := by
  apply strictMono_nat_of_lt_succ
  intro i
  apply lt_of_le_of_lt _ (a.layer (i+1)).large
  rw [a.step]; exact (a.layer i).grows

theorem tower : Tower a.S a.P := by
  refine ⟨a.strict.monotone,fun i => ?_,fun i => (a.layer i).close⟩
  rw [a.step]; exact (a.layer i).step

theorem pos {d} (hd : d ∈ a.A) : 0 < d := by
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hd
  exact a.positive i d hi

theorem avoids : Disjoint a.A E := by
  apply Set.disjoint_left.mpr
  intro d hd
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hd
  change d ∈ a.S i at hi
  induction i with
  | zero => simp [a.init] at hi
  | succ i ih =>
    rw [a.step,mem_union] at hi
    exact hi.elim ih ((a.layer i).clean d)

theorem target (i : ℕ) : gap (phase (a.S (i+1))) Z ≤ 4*q (i+1) := by
  rw [a.step]; exact (a.layer i).target

theorem errors : Summable fun i => gap (phase (a.S i)) Z := by
  apply (summable_nat_add_iff 1).mp
  exact Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
    a.target (q_tail.summable.mul_left 4)

theorem budget_nonneg (i : ℕ) : 0 ≤ a.budget i :=
  add_nonneg (integral_nonneg fun _ => norm_nonneg _) (mul_nonneg (by norm_num) (q_pos _).le)

theorem budgets : Summable a.budget := a.errors.add (q_tail.summable.mul_left 6)

theorem ordinary (i X) : mean X (fun m => cost (atPos (a.T i) (m+1))) ≤ a.budget i :=
  (a.layer i).charge X

theorem random (i) : ∫ u, cost (N (a.T i) u) ∂μ ≤ a.budget i := by
  have ht := (a.layer i).positive
  have hh : Cyl (span (a.T i)) (fun u => cost (N (a.T i) u)) :=
    fun _ _ he => congrArg cost (((size_span _).cyl ht.span_pos) he)
  rw [sample_integral hh ht.span_pos]
  simp only [N_nat ht]
  exact a.ordinary _ _

end Family

end Carries
