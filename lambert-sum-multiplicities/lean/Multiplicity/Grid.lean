module
public import Multiplicity.Extend
public import Multiplicity.Block

@[expose] public section
namespace Multiplicity
open Finset LargeBases
noncomputable section

variable {b s a : ℕ} {K x : ℝ} {f : ℕ → ℕ}

theorem skip (hb : 2 ≤ b) (hf : ∀ i, f i < b)
    (hx : value f b ≤ 1/(b:ℝ)^s) {j : ℕ} (hj : 0 < j) (hjs : j ≤ s) : f j = 0 := by
  have hp := one_lt hb
  have hw := (one_div_le_one_div_of_le (by positivity : (0:ℝ) < (b:ℝ)^j)
    (pow_le_pow_right₀ hp.le hjs)).trans_lt (w_gt hb hj)
  have ht := (gap hb hf hj).1
  have hu : (f j:ℝ)*w b j ≤ pref b f j := by
    apply single_le_sum _ (mem_range.mpr (Nat.lt_succ_self j))
    intro i _
    by_cases e : i = 0
    · simp [w,e]
    · exact mul_nonneg (by positivity) (w_pos hb (Nat.pos_of_ne_zero e)).le
  by_contra h
  have hm : (1:ℝ) ≤ f j := by exact_mod_cast Nat.pos_of_ne_zero h
  linarith [mul_le_mul_of_nonneg_right hm (w_pos hb hj).le]

theorem missing (hb : 4 ≤ b) (hs : 2 ≤ s) {k : ℕ} (hk : 1 ≤ k) (hk' : k < b)
    (hf : ∀ i, f i < b) : value f b ≠ (k:ℝ)*((b:ℝ)^s+1)/(b:ℝ)^(2*s) := by
  intro hv
  have hb' : 2 ≤ b := by omega
  have bp := one_lt hb'
  have hx : value f b ≤ 1/(b:ℝ)^(s-1) := by
    have hk₀ : (k:ℝ) + 1 ≤ b := by exact_mod_cast hk'
    have hbs : (b:ℝ) ≤ (b:ℝ)^s := le_self_pow₀ bp.le (by omega)
    rw [hv,two_mul,pow_add]
    apply (div_le_iff₀ (by positivity)).mpr
    rw [show (1/(b:ℝ)^(s-1))*((b:ℝ)^s*(b:ℝ)^s) = (b:ℝ)*(b:ℝ)^s by
      conv_lhs => arg 2; arg 1; rw [← Nat.sub_add_cancel (show 1 ≤ s by omega),pow_succ]
      field_simp]
    nlinarith
  have hp : pref b f s = f s * w b s := by
    unfold pref
    rw [sum_eq_single_of_mem s (mem_range.mpr (by omega))]
    intro d hd he
    by_cases e : d = 0
    · simp [w,e]
    have := mem_range.mp hd
    rw [skip hb' hf hx (by omega : 0 < d) (by omega)]
    simp
  have hv' : (b:ℝ)^(2*s)*value f b = k*((b:ℝ)^s+1) := by rw [hv]; field_simp
  have he : (b:ℝ)^(2*s)*pref b f s = (f s:ℝ)*((b:ℝ)^s+1+w b s) := by
    rw [hp,mul_left_comm,scale_w hb' hs]
  have hw := w_pos hb' (show 0 < s by omega)
  rcases le_or_gt k (f s) with h | h
  · have ht := (gap hb' hf (show 0 < s by omega)).1
    have ht' := mul_le_mul_of_nonneg_left (sub_nonneg.mp ht) (show (0:ℝ) ≤ (b:ℝ)^(2*s) by positivity)
    rw [he,hv'] at ht'
    have hk₁ : (1:ℝ) ≤ k := by exact_mod_cast hk
    have hk₂ : (k:ℝ) ≤ f s := by exact_mod_cast h
    nlinarith [mul_le_mul_of_nonneg_right hk₂ (show (0:ℝ) ≤ (b:ℝ)^s by positivity)]
  · have ht := mul_lt_mul_of_pos_left (after_lt hb' hf s) (show 0 < (b:ℝ)^(2*s) by positivity)
    rw [mul_sub,hv',he] at ht
    have hE := budget hb hs (hf s)
    unfold reserve at hE
    have hc : (b:ℝ)^(2*s)*(1/(b:ℝ)^s) = (b:ℝ)^s := by rw [two_mul,pow_add]; field_simp
    have hk₂ : (f s:ℝ) + 1 ≤ k := by exact_mod_cast h
    linarith [mul_le_mul_of_nonneg_right hk₂ (show (0:ℝ) ≤ (b:ℝ)^s by positivity)]

theorem fine_exists (hb : 4 ≤ b) (hs : 2 ≤ s) (ha : a ≤ b^(s+1))
    (hk : 2*K < b) (supply : Supply K) (hne : ¬ (b^s+1) ∣ a) :
    ∃! g, Represents b (a/(b:ℝ)^(2*s)) g := by
  have hb' : 2 ≤ b := by omega
  let i := a/(b^s+1)
  let d := a%(b^s+1)-1
  have hi : i < b := by
    apply (Nat.div_lt_iff_lt_mul (by omega : 0 < b^s+1)).mpr
    rw [pow_succ] at ha
    nlinarith
  have hr := Nat.mod_lt a (show 0 < b^s+1 by omega)
  rw [Nat.dvd_iff_mod_eq_zero] at hne
  have hd : d < b^s := by unfold d; omega
  have he : (a:ℝ) = ((b:ℝ)^s+1)*i+d+1 := by
    exact_mod_cast (show a = (b^s+1)*i+d+1 by
      unfold i d
      have := Nat.div_add_mod a (b^s+1)
      omega)
  obtain ⟨f,hf,h0,_,hl,hu⟩ := block hb' hs hi hd
  rw [← two_mul] at hl hu
  let B := (b:ℝ)^(2*s)
  have hB : 0 < B := by unfold B; positivity
  have H : B*(pref b f (2*s) - i*w b s - d/B) =
      B*pref b f (2*s) - i*((b:ℝ)^s+1+w b s) - d := by
    rw [mul_sub,mul_sub,mul_div_cancel₀ _ hB.ne',mul_left_comm B (i:ℝ),scale_w hb' hs]
  have hL := mul_nonneg hB.le hl
  have hU := mul_lt_mul_of_pos_left (lt_of_lt_of_le
    (lt_add_of_pos_right _ (reserve_pos hb' (2*s))) hu) hB
  rw [H] at hL hU
  have hg := budget hb hs hi
  have heq : B*((a:ℝ)/B) = a := mul_div_cancel₀ _ hB.ne'
  have h1 : B*(1/B) = 1 := mul_div_cancel₀ _ hB.ne'
  change (i:ℝ)*w b s + B*reserve b s < 1 at hg
  have hR : 0 < (a:ℝ)/B-pref b f (2*s) ∧ (a:ℝ)/B-pref b f (2*s) ≤ 1/B := by
    have hw := mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) (w_pos hb' (by omega : 0 < s)).le
    constructor
    · apply (mul_lt_mul_iff_of_pos_left hB).mp
      linarith
    · apply (mul_le_mul_iff_of_pos_left hB).mp
      linarith
  obtain ⟨g,hg',_⟩ := extend hb' hk supply (show 1 ≤ 2*s by omega)
    ⟨(a:ℤ),by push_cast; exact heq.symm⟩ hf (h0 _ (by omega)) (h0 _ (by omega)) hR
  exact ⟨g,hg',fun g' h => unique hb' h hg'⟩

theorem coarse (hb : 4 ≤ b) (hs : 2 ≤ s) (ha : 1 ≤ a) (ha' : a ≤ b^s)
    (hk : 2*K < b) (supply : Supply K) :
    ∃! g, Represents b (a/(b:ℝ)^(2*s-1)) g := by
  have hc : (b^s+1).Coprime b := by
    have he : (b^s+1).Coprime (b^s) := by simp
    exact he.of_dvd_right (dvd_pow_self b (by omega))
  have hn : ¬ (b^s+1) ∣ a*b := fun he => by
    have := Nat.le_of_dvd ha (hc.dvd_of_dvd_mul_right he)
    omega
  have h := fine_exists hb hs (show a*b ≤ b^(s+1) by rw [pow_succ]; gcongr) hk supply hn
  rw [Nat.cast_mul,show (b:ℝ)^(2*s) = (b:ℝ)^(2*s-1)*b by
    rw [← pow_succ,Nat.sub_add_cancel (by omega)],mul_div_mul_right _ _ (by positivity : (b:ℝ) ≠ 0)] at h
  exact h

end
end Multiplicity
