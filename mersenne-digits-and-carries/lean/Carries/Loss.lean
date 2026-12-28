module
public import Carries.Gather

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

namespace Pool.Groups
open scoped Classical
variable {K X Y : ℕ} {r δ : ℝ} (a : Groups K)

def w (v : ℕ) := a.W (a.hits (v+1))
def loss (v : ℕ) := (1 - miss a.gate v) * ∑ i, miss (a.part i) v
def fee (v : ℕ) := (K:ℝ) * miss a.gate v + a.loss v

theorem hit_miss {s : Finset ℕ} (hs : s ⊆ a.pool) (v : ℕ) :
    hit (a.hits (v+1)) s = 1 - miss s v := by
  have hh : a.hits (v+1) ∩ s = ∅ ↔ ¬∃ p ∈ s, p ∣ v+1 := by
    rw [← not_nonempty_iff_eq_empty]
    exact not_congr ⟨fun ⟨p,h⟩ => ⟨p,(mem_inter.mp h).2,
      (mem_filter.mp (mem_inter.mp h).1).2⟩,
      fun ⟨p,h,h'⟩ => ⟨p,mem_inter.mpr ⟨mem_filter.mpr ⟨hs h,h'⟩,h⟩⟩⟩
  simp only [hit,hh,miss]
  split_ifs <;> simp_all

theorem w_eq (v : ℕ) : a.w v = K - a.fee v := by
  rw [w,W,a.hit_miss a.gate_sub]
  simp only [fun i => a.hit_miss (a.part_sub i) v, sum_sub_distrib,sum_const,
    card_univ,Fintype.card_fin,nsmul_eq_mul,fee,loss]
  ring

theorem loss_nn (v : ℕ) : 0 ≤ a.loss v :=
  mul_nonneg (sub_nonneg.mpr (bounds _ _).2) (sum_nonneg fun _ _ => (bounds _ _).1)

theorem fee_nn (v : ℕ) : 0 ≤ a.fee v :=
  add_nonneg (mul_nonneg (by positivity) (bounds _ _).1) (a.loss_nn v)

theorem w_nn (v : ℕ) : 0 ≤ a.w v := by
  unfold w W hit
  exact mul_nonneg (by split <;> simp) (sum_nonneg fun _ _ => by split <;> simp)

theorem w_le (v : ℕ) : a.w v ≤ K := by rw [a.w_eq]; exact sub_le_self _ (a.fee_nn v)

theorem w_nat (v : ℕ) : ∃ t : ℕ, a.w v = t := by
  refine ⟨(if a.hits (v+1) ∩ a.gate = ∅ then 0 else 1) *
    ∑ i, (if a.hits (v+1) ∩ a.part i = ∅ then 0 else 1),?_⟩
  simp [w,W,hit,Nat.cast_sum]

theorem w_case (v : ℕ) :
    a.w v = 0 ∨ a.w v = K ∨ 1 ≤ a.loss v := by
  by_cases h : ∃ p ∈ a.gate, p ∣ v+1
  · have he : miss a.gate v = 0 := ite_eq_left h
    have hf := a.w_eq v
    obtain ⟨t,ht⟩ := a.w_nat v
    rw [fee,he,mul_zero,zero_add] at hf
    right
    by_cases h1 : t = K
    · exact Or.inl (by rw [ht,h1])
    have h2 : t ≤ K := by exact_mod_cast (ht ▸ a.w_le v : (t:ℝ) ≤ K)
    have h3 : (t:ℝ) + 1 ≤ K := by exact_mod_cast (show t+1 ≤ K by omega)
    exact Or.inr (by linarith)
  left
  rw [w,W,a.hit_miss a.gate_sub,miss,ite_eq_right h,sub_self,zero_mul]

theorem fee_case (v : ℕ) : a.w v = K ∨ 1 ≤ a.fee v := by
  obtain ⟨t,ht⟩ := a.w_nat v
  by_cases h : t = K
  · exact Or.inl (by rw [ht,h])
  have h2 : t ≤ K := by exact_mod_cast (ht ▸ a.w_le v : (t:ℝ) ≤ K)
  have h3 : (t:ℝ) + 1 ≤ K := by exact_mod_cast (show t+1 ≤ K by omega)
  exact Or.inr (by linarith [a.w_eq v])

theorem loss_bound (ha : a.Ready Y r δ) (hd : 0 < δ) (hr : Real.exp (-r) ≤ δ)
    (hx : 0 < X) : mean X a.loss ≤ K * (2 * δ) := by
  by_cases h : ∃ p ∈ a.gate, p ≤ X
  · obtain ⟨p,hp,hu⟩ := h
    have hb (i : Fin K) : mean X (miss (a.part i)) ≤ 2 * δ := by
      apply (incomplete (ha.2.1 i).1 hx).trans
      rw [two_mul]
      refine add_le_add ((Real.exp_le_exp.mpr (neg_le_neg
        (ha.2.1 i).2.2.1)).trans hr) ((div_le_iff₀ (by positivity)).mpr ?_)
      exact (ha.2.2 p hp i).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hu) hd.le)
    apply le_trans (b := mean X (fun v => ∑ i, miss (a.part i) v))
    · exact mean_mono fun v _ => mul_le_of_le_one_left (sum_nonneg fun _ _ =>
        (bounds _ _).1) (sub_le_self _ (bounds _ _).1)
    rw [mean_sum univ X (fun i => miss (a.part i))]
    simpa using sum_le_sum (s := univ) (fun i _ => hb i)
  have hz : mean X a.loss ≤ mean X (fun _ => 0) := by
    apply mean_mono
    intro v hv
    have hm : ¬∃ p ∈ a.gate, p ∣ v+1 := by
      rintro ⟨p,hp,he⟩
      exact h ⟨p,hp,(Nat.le_of_dvd (by omega) he).trans hv⟩
    simp [loss,miss,hm]
  rw [mean_const hx] at hz
  exact hz.trans (by positivity)

theorem fee_bound (ha : a.Ready Y r δ) (hd : 0 < δ) (hr : Real.exp (-r) ≤ δ)
    (hx : 0 < X) (hs : span a.pool ∣ X) : mean X a.fee ≤ K * (3 * δ) := by
  have hm := (rare ha.1.1 hx ((span_dvd a.gate_sub).trans hs)).trans
    ((Real.exp_le_exp.mpr (neg_le_neg ha.1.2.2.1)).trans hr)
  unfold fee
  rw [mean_add,mean_scale]
  linarith [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) K),
    a.loss_bound ha hd hr hx]

end Pool.Groups

end Carries
