module
public import Carries.Rotate

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

theorem rot_fixed {y : ℝ} {L : ℕ} (h : Int.fract (2^L*y) = Int.fract y) :
    Rot y L := by
  refine rot_iff.mpr ⟨⌊2^L*y⌋-⌊y⌋,?_⟩
  rw [Int.fract,Int.fract] at h
  push_cast
  linarith

theorem repeats (r : ℚ) : ∃ a L : ℕ, 0 < L ∧ Rot ((2:ℝ)^a*r) L := by
  choose z hz using grid r
  have ht : 0 < (2:ℝ)*r.den := by have := r.den_pos; positivity
  have hm (m : ℕ) : 0 ≤ z m ∧ z m < 2*(r.den:ℤ) := by
    have h1 : 0 ≤ (z m:ℝ) := by rw [← hz]; exact mul_nonneg ht.le (Int.fract_nonneg _)
    have h2 : (z m:ℝ) < 2*r.den := by
      rw [← hz]; exact mul_lt_of_lt_one_right ht (Int.fract_lt_one _)
    exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
  let f (m : ℕ) : Fin (2*r.den) := ⟨(z m).toNat, by specialize hm m; omega⟩
  obtain ⟨u,v,hn,he⟩ := Finite.exists_ne_map_eq_of_infinite f
  obtain ⟨a,b,hab,he'⟩ : ∃ a b, a < b ∧ f a = f b := by
    rcases lt_or_gt_of_ne hn with h|h
    · exact ⟨u,v,h,he⟩
    exact ⟨v,u,h,he.symm⟩
  have hi : (z a).toNat = (z b).toNat := congrArg Fin.val he'
  have hj : z b = z a := by have := hm a; have := hm b; omega
  refine ⟨a,b-a,by omega,rot_fixed ?_⟩
  rw [← mul_assoc, ← pow_add,Nat.sub_add_cancel hab.le]
  exact mul_left_cancel₀ ht.ne' ((hz b).trans ((congrArg Int.cast hj).trans (hz a).symm))

theorem target (r : ℚ) :
    ∃ s : ℝ, (∃ L, 0 < L ∧ Rot s L) ∧ ∀ᶠ m : ℕ in atTop,
      Int.fract (2^m*s) = Int.fract ((2:ℝ)^m*r) := by
  obtain ⟨a,L,hl,h⟩ := repeats r
  have he (u k : ℕ) : Int.fract (2^(u+a+k)* (r:ℝ)) =
      Int.fract (2^(k+u)*((2:ℝ)^a*r)) := by
    rw [show u+a+k = k+u+a by omega,pow_add,mul_assoc]
  have hh (u : ℕ) : Int.fract (2^(u+a)*((2:ℝ)^(a*L)*r)) =
      Int.fract ((2:ℝ)^(u+a)*r) := by
    rw [← mul_assoc,← pow_add, he u, h.repeatAt, pow_add, mul_assoc]
  refine ⟨2^(a*L)*(r:ℝ),⟨L,hl,rot_fixed ?_⟩,?_⟩
  · have ha : a ≤ a*L := Nat.le_mul_of_pos_right _ hl
    have hr (k) : Int.fract (2^k*((2:ℝ)^(a*L)*r)) =
        Int.fract (2^(a*L-a+k)*((2:ℝ)^a*r)) := by
      rw [← he,show k+a+(a*L-a) = k+a*L by omega,pow_add, mul_assoc]
    refine (hr L).trans ((h (a*L-a)).trans ?_)
    simpa using (hr 0).symm
  filter_upwards [eventually_ge_atTop a] with m hm
  exact Nat.sub_add_cancel hm ▸ hh (m-a)

theorem transfer {y r s : ℝ}
    (he : ∀ᶠ m : ℕ in atTop, Int.fract (2^m*s) = Int.fract (2^m*r))
    (h : Tendsto (fun X => mean X (err y s)) atTop (𝓝 0)) :
    Tendsto (fun X => mean X (err y r)) atTop (𝓝 0) := by
  obtain ⟨a,ha⟩ := eventually_atTop.1 he
  have ht : Tendsto (fun X : ℕ => (a:ℝ)/X) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hu := h.add ht
  rw [add_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun X => mean_nonneg (fun _ => Int.fract_nonneg _) X)
  intro X
  simp only [mean,← add_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ∑ m ∈ range X, (err y s m + if m < a then (1:ℝ) else 0) := by
      apply sum_le_sum
      intro m _
      split
      · exact (Int.fract_lt_one _).le.trans (le_add_of_nonneg_left (Int.fract_nonneg _))
      rename_i hm
      simp only [err, mul_sub,add_zero]
      rw [← Int.fract_sub_fract _ (2^m*s),ha m (by omega),Int.fract_sub_fract]
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
      exact add_le_add le_rfl (Nat.cast_le.mpr ((card_le_card
        (show (range X).filter (· < a) ⊆ range a from fun _ hm =>
          mem_range.mpr (mem_filter.mp hm).2)).trans_eq (card_range _)))

end Carries
