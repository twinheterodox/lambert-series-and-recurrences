module
public import Carries.Window
public import Carries.Charges

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory
open scoped Classical

variable {h k : Cut → ℕ} {D B : ℕ}

lemma window_size (B : ℕ) : (#(Ioc (-(B:ℤ)) B) : ℝ) = 2*B := by
  rw [Int.card_Ioc,show ((B:ℤ) - -(B:ℤ)).toNat = 2*B by omega]
  push_cast
  rfl

lemma inside_sum {r : ℕ} (hr : r ≤ B) :
    ∑ j ∈ Ioc (-(B:ℤ)) B, (if inside j r then (1:ℝ) else 0) = 2*r := by
  have he : (Ioc (-(B:ℤ)) B).filter (fun j => inside j r) = Ioc (-(r:ℤ)) r := by
    apply Finset.ext; intro j
    rw [Finset.mem_filter,mem_Ioc,mem_Ioc,inside]
    omega
  rw [sum_boole,he,window_size]

lemma visits_bounds (B h u) : 0 ≤ visits B h u ∧ visits B h u ≤ 2*B := by
  constructor
  · exact sum_nonneg fun _ _ => by split <;> norm_num
  unfold visits
  refine (sum_le_sum (g := fun _ => (1:ℝ)) fun _ _ => by split <;> norm_num).trans_eq ?_
  rw [sum_const,nsmul_eq_mul,mul_one,window_size]

lemma visits_mono (hk : ∀ u, k u ≤ h u) (B u) : visits B k u ≤ visits B h u := by
  refine sum_le_sum fun j _ => ?_
  have := hk (u+j)
  unfold inside
  split <;> split <;> first | norm_num; done | omega

lemma Cyl.visits (hh : Cyl D h) (B) : Cyl D (Carries.visits B h) := by
  intro u v h
  exact sum_congr rfl fun j _ => by rw [hh (h.add _)]

lemma Cyl.square {f : Cut → ℝ} (hf : Cyl D f) : Cyl D (fun u => (f u)^2) :=
  fun _ _ hs => congrArg (· ^ 2) (hf hs)

lemma Cyl.real {f : Cut → ℕ} (hf : Cyl D f) : Cyl D (fun u => (f u:ℝ)) :=
  fun _ _ hs => congrArg Nat.cast (hf hs)

lemma visit_mean (hh : Cyl D h) (hd : 0 < D) (hb : ∀ u, h u ≤ B) :
    ∫ u, visits B h u ∂μ = 2 * ∫ u, (h u : ℝ) ∂μ := by
  let a := fun (j : ℤ) (u : Cut) => if inside j (h u) then (1:ℝ) else 0
  have hc (j) : Cyl D (a j) := by intro u v he; unfold a; rw [hh he]
  let s := Ioc (-(B:ℤ)) B
  change ∫ u, ∑ j ∈ s, a j (u+j) ∂μ = _
  rw [integral_finsetSum s (fun j _ => cyl_int ((hc j).shift j) hd)]
  simp_rw [integral_add_right_eq_self (a _) _]
  rw [← integral_finsetSum s (fun j _ => cyl_int (hc j) hd), ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun u => inside_sum (hb u))

end Carries
