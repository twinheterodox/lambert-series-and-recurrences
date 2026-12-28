module
public import Carries.ApproxVal

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory
open scoped Classical

variable {T : Cut → ℤ} {M b : ℕ}

lemma OfValuations.valued (hv : OfValuations T) (ht : Measurable T) : Valued T := by
  intro ε hε
  obtain ⟨s,hs⟩ := ((high_tail ht).eventually (gt_mem_nhds
    (show 0 < ε/2 by positivity))).exists
  change μ.real (high T s) < ε/2 at hs
  obtain ⟨D,t,hd,hv',h⟩ := hv.finite ht (Icc (-(2:ℤ)^s) (2^s)) (show 0 < ε/2 by positivity)
  refine ⟨D,hd,t,hv',?_⟩
  have he : disagree t T ⊆ {u | T u ∈ Icc (-(2:ℤ)^s) (2^s) ∧ t u ≠ T u} ∪ high T s := by
    intro u hu
    by_cases hh : (2:ℤ)^s ≤ 2*|T u|
    · exact Or.inr hh
    exact Or.inl ⟨mem_Icc.mpr (by have := abs_le.mp (show |T u| ≤ 2^s by
                                    linarith [abs_nonneg (T u)]); exact this),hu⟩
  exact lt_of_le_of_lt ((measureReal_mono he).trans (measureReal_union_le _ _)) (by linarith)

def collect (b : ℕ) (f : Cut → ℤ) : ℕ → Cut → ℤ
  | 0, _ => 0
  | n+1, u => b * collect b f n u + f (u+↑(n+1:ℕ))

lemma collect_step (n : ℕ) (u : Cut) :
    collect b T n (u+1) = b * collect b T n u - (b:ℤ)^n * T (u+1) +
      T (u+↑(n+1:ℕ)) := by
  induction n with
  | zero => simp [collect]
  | succ n ih =>
    rw [collect,collect,ih,pow_succ,show u+1+↑(n+1:ℕ) = u+↑(n+1+1:ℕ) by push_cast; ring]
    ring

lemma Cyl.collect (ht : Cyl M T) (n) : Cyl M (Carries.collect b T n) := by
  induction n with
  | zero => intro u v he; rfl
  | succ n ih =>
    intro u v he
    rw [Carries.collect,Carries.collect,ih he,ht (he.add _)]

lemma table_val (M : ℕ) (c : ℕ → ℤ) : Val M (table M c) := by
  intro u v he
  refine sum_congr rfl fun d hd => ?_
  simp only [he d (Nat.mem_divisors.mp hd).1]

theorem FiniteTable.hasCarry (hf : FiniteTable T) (hb : 2 ≤ b) : HasCarry b T := by
  obtain ⟨M,hm,c,he⟩ := hf
  have hc := (table_val M c).cyl hm
  have hh : 1 < b^M := one_lt_pow₀ (by omega) hm.ne'
  refine ⟨b^M-1,by omega,collect b (table M c) M,((hc.collect _).cont hm).measurable,?_⟩
  filter_upwards [(measurePreserving_add_right μ (1:Cut)).quasiMeasurePreserving.ae he] with u hu
  change T (u+1) = table M c (u+1) at hu
  have ha : Same M (u+↑(M+1:ℕ)) (u+1) := by intro hd; simp
  rw [hu,collect_step,hc ha,Nat.cast_sub hh.le,Nat.cast_pow,Nat.cast_one]
  ring

end Carries
