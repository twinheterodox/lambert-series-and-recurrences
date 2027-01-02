module
public import OppositeCarries.Covers

@[expose] public section

namespace OppositeCarries
open Finset Filter
open scoped Classical Topology
noncomputable section

open Real

/-- Least number of length-m cylinders covering the messages at a fixed sum. -/
def msgNumber (b D : ℕ) (x : ℝ) (m : ℕ) :=
  sInf {n : ℕ | ∃ s : Finset (Prefix m), #s = n ∧
    ∀ a, Valid D a → value a b = x → word m (read b a) ∈ s}

/-- Least number of closed intervals of length b^(-m) covering sums at a fixed message. -/
def realNumber (b D : ℕ) (e : Row) (m : ℕ) :=
  sInf {n : ℕ | ∃ s : Finset ℝ, #s = n ∧
    ∀ a, Valid D a → read b a = e → ∃ y ∈ s, value a b ∈ Set.Icc y (y+scale b m)}

/-- Upper box dimension at the geometric scales of the paper, with log 0 = 0. -/
def upperBox (b : ℕ) (count : ℕ → ℕ) :=
  limsup (fun m => log (count m) / ((m:ℝ)*log b)) atTop

variable {b D m : ℕ} {C x : ℝ} {e : Row} {count : ℕ → ℕ}

lemma MsgCover.exact_le {s : Finset (Prefix m)} (h : MsgCover b D m x s) (hb : 2 ≤ b) :
    msgNumber b D x m ≤ #s := by
  refine Nat.sInf_le ⟨s,rfl,fun a ha he => h a ha ?_⟩
  rw [he]
  exact ⟨le_rfl,le_add_of_nonneg_right (scale_pos hb m).le⟩

lemma RealCover.exact_le {s : Finset ℝ} (h : RealCover b D m e s) :
    realNumber b D e m ≤ #s :=
  Nat.sInf_le ⟨s,rfl,fun a ha he => h a ha (congrArg (word m) he)⟩

lemma rate_pos (hb : 2 ≤ b) : 0 < rate b := by
  have ht : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hi : (b:ℝ)⁻¹ ≤ (2:ℝ)⁻¹ := by gcongr
  rw [rate_eq hb]
  linarith [one_sub_inv_le_log_of_pos (by linarith : 0 < (b:ℝ)),(fraction_range hb).2]

lemma delta_pos (hb : 2 ≤ b) : 0 < delta b := by
  have ht := log_pos (one_lt hb)
  have hv : 0 < (b:ℝ)-1 := by linarith [one_lt hb]
  unfold delta
  positivity

lemma log_bound (hb : 2 ≤ b) (hC : 1 ≤ C) {k : ℕ}
    (hk : (k:ℝ) ≤ C*growth b m) : log k ≤ log C + rate b * m := by
  by_cases h : k = 0
  · rw [h,Nat.cast_zero,log_zero]
    exact add_nonneg (log_nonneg hC) (mul_nonneg (rate_pos hb).le (by positivity))
  rw [growth_eq hb] at hk
  have ht := log_le_log (by positivity : 0 < (k:ℝ)) hk
  rwa [log_mul (by linarith : C ≠ 0) (exp_pos _).ne',log_exp] at ht

lemma upper_bound (hb : 2 ≤ b) (hC : 1 ≤ C)
    (h : ∀ m ≥ 1, (count m:ℝ) ≤ C * growth b m) : upperBox b count ≤ 1-delta b := by
  have hp := log_pos (one_lt hb)
  have ht : Tendsto (fun m : ℕ => log C / ((m:ℝ)*log b)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_mul_const hp)
  apply le_of_forall_pos_le_add
  intro ε hε
  apply limsup_le_of_le (isCoboundedUnder_le_of_le _ (x:=(0:ℝ))
    (fun i => div_nonneg (log_natCast_nonneg _) (by positivity)))
  filter_upwards [ht.eventually (gt_mem_nhds hε),eventually_ge_atTop 1] with m he hm
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  refine (div_le_div_of_nonneg_right (log_bound hb hC (h m hm)) (by positivity)).trans ?_
  rw [add_div,add_comm,rate,show (1-delta b)*log b*m/((m:ℝ)*log b) = 1-delta b by field_simp]
  exact add_le_add_right (le_of_lt he) _

theorem dimensions (hb : 2 ≤ b) (hd : D < b^2) :
    0 < delta b ∧
    (∀ x, upperBox b (msgNumber b D x) ≤ 1-delta b) ∧
    (∀ e, Message b e → upperBox b (realNumber b D e) ≤ 1-delta b) := by
  obtain ⟨C,hC,h⟩ := uniform_bounds hb
  refine ⟨delta_pos hb,fun x => upper_bound hb hC ?_,fun e he => upper_bound hb hC ?_⟩
  · intro m hm
    obtain ⟨s,hs,ht⟩ := (h D hd m hm).1 x
    exact (Nat.cast_le.mpr (hs.exact_le hb)).trans ht
  · intro m hm
    obtain ⟨s,hs,ht⟩ := (h D hd m hm).2 e he
    exact (Nat.cast_le.mpr hs.exact_le).trans ht

end
end OppositeCarries
