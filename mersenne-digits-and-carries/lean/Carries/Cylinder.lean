module
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Carries.Cuts
public import Carries.Means

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory
open scoped Classical

def Same (d : ℕ) (u v : Cut) : Prop := ∀ hd : 0 < d, res d hd u = res d hd v

def Cyl {α : Type*} (d : ℕ) (f : Cut → α) : Prop :=
  ∀ ⦃u v⦄, Same d u v → f u = f v

variable {α : Type*} {d e : ℕ} {u v : Cut} {f : Cut → α}

theorem Same.mono (hs : Same e u v) (he : 0 < e) (h : d ∣ e) : Same d u v := by
  intro hd
  rw [← compatible hd he h u,← compatible hd he h v,hs he]

theorem Same.add (hs : Same d u v) (w : Cut) : Same d (u+w) (v+w) := by
  intro hd
  rw [map_add,map_add,hs hd]

theorem Cyl.mul (hf : Cyl d f) (he : 0 < e) (h : d ∣ e) : Cyl e f :=
  fun _ _ hs => hf (hs.mono he h)

def rep (d : ℕ) (hd : 0 < d) (u : Cut) : ℕ := (res d hd u).val

theorem same_rep (hd : 0 < d) (u : Cut) : Same d u (rep d hd u) := by
  have : NeZero d := ⟨hd.ne'⟩
  intro h
  rw [map_natCast,rep,ZMod.natCast_zmod_val]

theorem Cyl.cont [TopologicalSpace α] (hf : Cyl d f) (hd : 0 < d) : Continuous f := by
  let g := fun z : ZMod d => f z.val
  have he : f = g ∘ res d hd := funext fun u => hf (same_rep hd u)
  rw [he]
  exact continuous_of_discreteTopology.comp (res_continuous _ _)

theorem Cyl.periodic (hf : Cyl d f) : Function.Periodic (fun i : ℕ => f i) d := by
  intro m
  apply hf
  intro hd
  simp

theorem Cyl.shift (hf : Cyl d f) (w : Cut) : Cyl d (fun u => f (u+w)) :=
  fun _ _ hs => hf (hs.add _)

lemma Cyl.sum {f : Cut → ℝ} (hf : Cyl d f) (hd : 0 < d) (u : Cut) :
    ∑ i ∈ range d, f (u + i) = ∑ i ∈ range d, f i := by
  have he := sample_perm hf.periodic hd (Nat.coprime_one_right d) (rep d hd u)
  simp only [mul_one] at he
  rw [← he]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.cast_add,add_comm (i:Cut)]
  exact hf ((same_rep hd u).add _)

lemma Cyl.integral {f : Cut → ℝ} (hf : Cyl d f) (hd : 0 < d) :
    ∫ u, f u ∂μ = mean d (fun i => f i) := by
  rw [mean,eq_div_iff (by positivity),mul_comm]
  calc
    _ = ∑ _i ∈ range d, ∫ u, f u ∂μ := by simp
    _ = ∑ i ∈ range d, ∫ u, f (u+i) ∂μ :=
      sum_congr rfl fun i _ => (integral_add_right_eq_self f (i:Cut)).symm
    _ = ∫ u, ∑ i ∈ range d, f (u+i) ∂μ :=
      (integral_finsetSum (range d) (μ := μ) (fun i _ => ((hf.shift (i:Cut)).cont hd).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))).symm
    _ = _ := by simp_rw [hf.sum hd]; simp

end Carries
