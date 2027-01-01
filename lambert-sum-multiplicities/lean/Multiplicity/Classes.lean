module
public import Multiplicity.Comparison

@[expose] public section
namespace Multiplicity.Primes
open Finset E257.Sieve Real
noncomputable section

def primes (X : ℕ) := (Ioo X (2*X)).filter Nat.Prime

def level (T : ℝ) := exp (T/10)
def edge (T : ℝ) := exp (T/1600000)

def classes (S : Finset ℕ) (W : ℕ) (T : ℝ) :=
  ∀ d a : ℕ, 0 < d → (d:ℝ) ≤ level T →
    classCount S (W*d) a * d ≤ 30000000 * tau d * S.card

variable {F : Distribution} {R I : Rules} {W r X J d : ℕ} {s : Bands} {T : ℝ}

theorem class_upper (h : Valid I s) (hl : loss s ≤ 1/4) (hw : 0 < W)
    (hd : 0 < d) (n a : ℕ) :
    classCount (survivors n I (remove s W)) (W*d) a ≤
      (n:ℝ)/(W*d:ℕ) * (2 * (tau d * mass I (remove s W))) + expense I s := by
  let t := remove s W
  have hcop : (W*d).Coprime (mods (remove t d)).prod := by
    rw [mods_remove]
    refine Nat.coprime_list_prod_right_iff.mpr fun p hp => ?_
    obtain ⟨hp₁,hp₂⟩ := List.mem_filter.mp hp
    unfold t at hp₁
    rw [mods_remove] at hp₁
    exact (Nat.coprime_mul_iff_left.mpr ⟨by simpa [keep] using (List.mem_filter.mp hp₁).2,
      by simpa [keep] using hp₂⟩)
  have htl : loss (remove t d) = loss s := by simp [loss,t,remove,Function.comp_def,Band.eps]
  have hz : survivors n I t ⊆ survivors n I (remove t d) := by
    intro x hx
    obtain ⟨hh,ht⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hh,fun p hp => ht p (by
      rw [mods_remove] at hp; exact (List.mem_filter.mp hp).1)⟩
  have ht := h.remove_mod W
  have h₁ := upper_class (ht.remove_mod d) (htl ▸ hl) (Nat.mul_pos hw hd) hcop n a
  have h₂ : classCount (survivors n I t) (W*d) a ≤ classCount (survivors n I (remove t d)) (W*d) a :=
    Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hz))
  have hm : mass I (remove t d) ≤ tau d * mass I t :=
    (mass_remove ht hd).trans (mul_le_mul_of_nonneg_right (two_le_tau hd) ht.mass_pos.le)
  exact h₂.trans (h₁.trans (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hm (by norm_num)) (by positivity))
    ((expense_remove t I d).trans (expense_remove s I W))))

theorem edge_eq (hJ : 0 < J) : Z T 8 J 1 = edge T := by
  rw [Z,cut,divisor_low hJ,edge]
  norm_num

theorem class_primes (h : Valid (inclZero R) s) (hl : loss s ≤ 1/4)
    (hw : 0 < W) (ht : 0 < T)
    (hr : ∀ p : ℕ, p.Prime → 0 ∉ R p)
    (hwz : (W:ℝ) ≤ edge T) (hzx : edge T ≤ X)
    (hc : ∀ p : ℕ, p.Prime → (p:ℝ) ≤ edge T → p ∈ mods s)
    (hc' : ∀ p ∈ mods s, (p:ℝ) ≤ edge T)
    (hex : expense (inclZero R) s ≤ level T)
    (hmain : X * density R (remove s W) ≤
      4*T*W.totient*(sift (primes X) W r R (remove s W)).card)
    (hsize : level T * level T ≤ (sift (primes X) W r R (remove s W)).card) :
    classes (sift (primes X) W r R (remove s W)) W T := by
  let S := sift (primes X) W r R (remove s W)
  have hz : 1 < edge T := Real.one_lt_exp_iff.mpr (by positivity)
  have hs : S ⊆ survivors (2*X) (inclZero R) (remove s W) := by
    intro x hx
    obtain ⟨hx,_,hx'⟩ := mem_filter.mp hx
    obtain ⟨hx,hxp⟩ := mem_filter.mp hx
    obtain ⟨hl',hu⟩ := mem_Ioo.mp hx
    refine mem_filter.mpr ⟨mem_range.mpr hu,fun p hp => ?_⟩
    have hp' := (h.remove_mod W).prime p hp
    rw [mods_remove] at hp
    have hh : p < x := lt_of_le_of_lt (Nat.cast_le.mp
      ((hc' p (List.mem_filter.mp hp).1).trans hzx)) hl'
    intro hm
    rcases mem_insert.mp hm with hm|hm
    · exact hp'.ne_one (((Nat.coprime_primes hp' hxp).mpr hh.ne).eq_one_of_dvd
        (Nat.dvd_of_mod_eq_zero hm))
    · exact hx' p (by rwa [mods_remove]) hm
  have hh := comparison h hw hr hz hwz hc
  rw [edge,log_exp] at hh
  have hφ := Nat.totient_pos.mpr hw
  have hm : X * mass (inclZero R) (remove s W) ≤ 6400000 * W * (S.card:ℝ) := by
    apply (mul_le_mul_iff_right₀ (show 0 < T*(W.totient:ℝ) by positivity)).mp
    change X * density R (remove s W) ≤ 4*T*W.totient*(S.card:ℝ) at hmain
    linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg X),
      mul_le_mul_of_nonneg_left hmain (Nat.cast_nonneg W)]
  intro d a hd hd'
  have hcc : classCount S (W*d) a ≤
      classCount (survivors (2*X) (inclZero R) (remove s W)) (W*d) a :=
    Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hs))
  have he : expense (inclZero R) s * d ≤ tau d * (S.card:ℝ) :=
    (mul_le_mul hex hd' (Nat.cast_nonneg d) (exp_pos _).le).trans
      (hsize.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (tau_ge_one hd)))
  refine (mul_le_mul_of_nonneg_right (hcc.trans (class_upper h hl hw hd (2*X) a))
    (Nat.cast_nonneg d)).trans ?_
  change _ ≤ 30000000 * tau d * S.card
  rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_mul,add_mul,
    show (2*(X:ℝ))/(W*d)*(2*(tau d*mass (inclZero R) (remove s W)))*d =
      4*tau d*((X:ℝ)*mass (inclZero R) (remove s W)/W) by field_simp; ring]
  have hmain' : X * mass (inclZero R) (remove s W) / W ≤ 6400000*(S.card:ℝ) :=
    (div_le_iff₀ (by positivity)).mpr (by linarith only [hm])
  have hτ := zero_le_one.trans (tau_ge_one hd)
  linarith only [mul_le_mul_of_nonneg_left hmain' hτ,he,mul_nonneg hτ
    (Nat.cast_nonneg (α:=ℝ) S.card)]

end
end Multiplicity.Primes
