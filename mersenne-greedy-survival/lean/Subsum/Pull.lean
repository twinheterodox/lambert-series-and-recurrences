module
public import Subsum.Mass

@[expose] public section

noncomputable section
namespace Subsum
open Finset

def sources (V a d e i : ℕ) := (Icc 1 V).filter (fun v => i*d = v/a+e ∧ a*d*i ≤ 2*v)

variable {a d e N v t i : ℕ} {C : ℝ} {K : MatrixN}

theorem source_bound (ha : 0 < a) (V d e i : ℕ) : #(sources V a d e i) ≤ a := by
  conv => rhs; rw [← card_range a]
  refine card_le_card_of_injOn (· % a) (fun v _ => mem_range.mpr (Nat.mod_lt v ha)) ?_
  intro v hv w hw he
  have hv' := (mem_filter.mp hv).2.1
  have hw' := (mem_filter.mp hw).2.1
  have hd : v / a = w / a := by omega
  change v % a = w % a at he
  have hg := Nat.mod_add_div v a
  rw [he,hd,Nat.mod_add_div] at hg
  exact hg.symm

def pull (N a d e : ℕ) (K : MatrixN) : MatrixN := fun v t =>
  ∑ i ∈ Icc 1 N, if i*d = v/a+e ∧ a*d*i ≤ 2*v then K i t else 0

theorem pull_nn (h : ∀ v t, 0 ≤ K v t) (N a d e v t : ℕ) : 0 ≤ pull N a d e K v t :=
  sum_nonneg fun _ _ => by split <;> first | exact h .. | exact le_rfl

theorem pull_min (h : ∀ v t, 0 ≤ K v t) (hi : i ∈ Icc 1 N)
    (he : i*d = v/a+e) (hu : a*d*i ≤ 2*v) (t : ℕ) : K i t ≤ pull N a d e K v t := by
  rw [pull,← sum_filter]
  exact single_le_sum (f:=fun i => K i t) (fun i _ => h i t) (mem_filter.mpr ⟨hi,he,hu⟩)

theorem ctrl_pull (ha : 0 < a) (hd : 0 < d) (N e : ℕ) (h : Control K C) :
    Control (pull N a d e K) (2*C/d) := by
  have hC := h.pos
  have hn := pull_nn h.nn N a d e
  refine ⟨hn,by positivity,?_⟩
  intro F A hf T
  have hA := hf.pos
  refine ⟨fun v => sum_nonneg fun t _ => mul_nonneg (hn v t) (hf.nn _),by positivity,fun V => ?_⟩
  let f := total K T F
  have hm : Mass f (C*A) := h.bound hf T
  let U := 2*V/(a*d)
  have hx : ∑ v ∈ Icc 1 V, total (pull N a d e K) T F v =
      ∑ i ∈ Icc 1 N, (#(sources V a d e i):ℝ)*f i := by
    have he (v : ℕ) : total (pull N a d e K) T F v =
        ∑ i ∈ Icc 1 N, if i*d = v/a+e ∧ a*d*i ≤ 2*v then f i else 0 := by
      unfold total pull
      simp only [sum_mul,ite_mul,zero_mul]
      rw [sum_comm]
      exact sum_congr rfl fun i _ => by
        by_cases hh : i*d = v/a+e ∧ a*d*i ≤ 2*v <;> simp [hh,f,total]
    simp_rw [he]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_filter,sum_const,nsmul_eq_mul]
    rfl
  rw [hx]
  have he : (∑ i ∈ Icc 1 N, (#(sources V a d e i):ℝ)*f i) ≤
      ∑ i ∈ Icc 1 U, (a:ℝ)*f i := by
    calc
      _ ≤ ∑ i ∈ Icc 1 N, if i ≤ U then (a:ℝ)*f i else 0 := by
        apply sum_le_sum
        intro i _
        split
        · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (source_bound ha ..)) (hm.nn _)
        · rename_i hgt
          have hg : sources V a d e i = ∅ := by
            apply eq_empty_of_forall_notMem
            intro v hv
            obtain ⟨hv,_,hu⟩ := mem_filter.mp hv
            apply hgt
            rw [Nat.le_div_iff_mul_le (by positivity : 0 < a*d),mul_comm i]
            exact hu.trans (Nat.mul_le_mul_left _ (mem_Icc.mp hv).2)
          simp [hg]
      _ ≤ _ := by
        rw [← sum_filter]
        refine sum_le_sum_of_subset_of_nonneg (fun i hi => mem_Icc.mpr
          ⟨(mem_Icc.mp (mem_filter.mp hi).1).1,(mem_filter.mp hi).2⟩) ?_
        exact fun i _ _ => mul_nonneg (by positivity) (hm.nn _)
  rw [← mul_sum] at he
  refine he.trans ((mul_le_mul_of_nonneg_left (hm.sum U) (by positivity : (0:ℝ) ≤ a)).trans ?_)
  have hu : (a:ℝ)*d*U ≤ 2*V := by exact_mod_cast (Nat.mul_div_le (2*V) (a*d))
  field_simp
  linarith [mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ C*A)]

end Subsum
