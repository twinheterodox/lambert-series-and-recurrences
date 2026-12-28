module
public import Carries.Residue

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open scoped Classical
variable {h a b : ℕ} [NeZero a] [NeZero b] {χ : AddChar (Space h a b) ℂ}

omit [NeZero a] in
lemma on_counts (hh : ∀ i : Fin h, χ (unit a b i) = 1) (w : Fin h → ZMod b) :
    χ (0,w) = 1 := by
  let v := fun i => (w i).val • unit a b i
  have he : (0,w) = ∑ i, v i := by
    apply Prod.ext
    · simp [v,unit,Prod.fst_sum]
    funext j
    simp only [Prod.snd_sum,Finset.sum_apply]
    rw [sum_eq_single j]
    · change w j = ((w j).val • (unit a b j).2) j
      rw [Pi.smul_apply]; simp [unit,nsmul_eq_mul]
    · intro i _ hi
      simp [v,unit,hi]
    simp
  rw [he]
  suffices ∀ s : Finset (Fin h), χ (∑ i ∈ s, v i) = 1 from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi,AddChar.map_add_eq_mul,ih,show v i = (w i).val • unit a b i from rfl,
      AddChar.map_nsmul_eq_pow,hh,one_pow,mul_one]

lemma clock_zero (hen : χ (1,0) ≠ 1) :
    Tendsto (fun X => avg X (fun m => χ (↑(m+1:ℕ),0))) atTop (𝓝 0) := by
  let f : ℕ → ℂ := fun m => χ (↑(m+1:ℕ),0)
  have hf : Function.Periodic f a := by intro m; simp [f]
  have shift (m : ℕ) : f (m+1) = χ (1,0)*f m := by
    unfold f
    rw [← AddChar.map_add_eq_mul]
    simp [add_comm]
  have he : avg a f = 0 := by
    have he := sum_range_succ' f a
    rw [sum_range_succ,show f a = f 0 by simpa using hf 0] at he
    simp_rw [shift,← mul_sum] at he
    simp only [add_left_inj] at he
    unfold avg
    rw [show ∑ m ∈ range a, f m = 0 from
      (mul_eq_zero.mp (show (χ (1,0)-1)*(∑ m ∈ range a, f m) = 0 by
        rw [sub_mul,one_mul,← he,sub_self])).resolve_left (sub_ne_zero.mpr hen), zero_div]
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have hl : Tendsto (fun X : ℕ => (a:ℝ)/X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hl
  filter_upwards [eventually_gt_atTop 0] with X hx
  simpa only [he,norm_zero,zero_add] using avg_fragment hf (NeZero.pos a) hx
    (fun _ => χ.norm_apply _)

lemma independent_clock (hn : χ ≠ 0) (hh : ∀ i : Fin h, χ (unit a b i) = 1)
    (v : ℕ → Space h a b) (hv : ∀ m, (v m).1 = ↑(m+1:ℕ)) :
    Tendsto (fun X => avg X (fun m => χ (v m))) atTop (𝓝 0) := by
  have hu (z : Space h a b) : χ z = χ (z.1,0) := by
    calc
      _ = χ ((z.1,0) + (0,z.2)) := by simp
      _ = _ := by rw [AddChar.map_add_eq_mul,on_counts hh,mul_one]
  have ha : χ (1,0) ≠ 1 := by
    intro he
    apply hn
    ext z
    rw [hu,show (z.1,(0 : Fin h → ZMod b)) = z.1.val • ((1,0) : Space h a b) by
      ext <;> simp [nsmul_eq_mul], AddChar.map_nsmul_eq_pow,he,one_pow]
    rfl
  simp_rw [fun m => hu (v m),hv]
  exact clock_zero ha

end Carries
