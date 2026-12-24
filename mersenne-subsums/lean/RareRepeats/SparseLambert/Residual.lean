module

public import RareRepeats.SparseLambert.Cancel
public import RareRepeats.SparseLambert.Decay

@[expose] public section
noncomputable section
namespace SparseLambert
open Finset

theorem empty_residue (n e t d s : ℕ) (h : Fits e (corner t d s ∅) n) (ht : t < e) :
    n%e = t := by
  have hx : n ≡ t [MOD e] := composite (fun p k hp hk => by
    simpa [corner] using h p k hp hk)
  exact (show n%e = t%e from hx).trans (Nat.mod_eq_of_lt ht)

theorem residual_bound (a : ℕ → ℤ) (b d h s n e : ℕ) (I : Finset ℕ)
    (hb : 2 ≤ b) (hd : 1 < d) (h₀ : 2^20 ≤ d.sqrt) (hh : h = 3*(Nat.log 2 d+1))
    (hs : s < d) (hc : d.Coprime s) (hi : I ⊆ d.primeFactors)
    (hw : s ∉ bad d (code d I) d.sqrt) (hn : Fits e (corner (d-h) d s I) n) :
    |remainder b d a I n e| * ((b:ℝ)^h*d^3) ≤ 2 * mass a e := by
  have hx := mass_pos a e
  unfold remainder
  split
  case isFalse => rw [abs_zero,zero_mul];positivity
  next he =>
    by_cases hz : e = 0
    · simp [hz,term,kernel_zero,mass]
    have hp : 0 < e := by omega
    have hh' : h ≤ d.sqrt := hh ▸ (offset b d hb (by omega) h₀).1
    have hl := Nat.sqrt_lt_self hd
    have hu : d.sqrt < e-n%e := by
      rcases I.eq_empty_or_nonempty with hI|hI
      · subst I
        have he' := Nat.le_of_dvd hp he.1
        have ht : d-h < e := by omega
        have hne : e ≠ d := fun h => he.2 ⟨rfl,h⟩
        have he₂ := Nat.le_of_dvd (show 0 < e-d by omega) (Nat.dvd_sub he.1 (dvd_refl d))
        rw [empty_residue _ _ _ _ _ hn ht]
        omega
      exact gap d _ s h e n I (by omega) hh' (by omega) hp he.1 hs hc hi hI hw hn
    rw [term_abs b a n e hb, mul_assoc,mul_comm 2]
    apply mul_le_mul_of_nonneg_left _ hx
    rw [← mul_assoc,hh]
    exact decay b e n _ d s I hb hp (by omega) h₀ (Nat.sub_le ..) hi hn hu

theorem prefix_identity (a : ℕ → ℤ) (b d h s Z : ℕ) (N : Finset ℕ → ℕ)
    (hd : 0 < d) (hZ : d < Z)
    (hn : ∀ I ⊆ d.primeFactors, Fits Z.factorial (corner (d-h) d s I) (N I)) :
    (∑ I ∈ d.primeFactors.powerset, (sign I : ℝ) * ∑ e ∈ range Z, term b a (N I) e) -
      term b a (N ∅) d =
      ∑ I ∈ d.primeFactors.powerset, (sign I : ℝ) * ∑ e ∈ range Z, remainder b d a I (N I) e := by
  rw [sub_eq_iff_eq_add]
  have hmain : term b a (N ∅) d = ∑ e ∈ range Z, if e=d then term b a (N ∅) e else 0 := by
    rw [sum_ite_eq',ite_eq_left (mem_range.mpr hZ)]
  simp only [mul_sum]
  rw [hmain,sum_comm,sum_comm (s := d.primeFactors.powerset),← sum_add_distrib]
  apply sum_congr rfl
  intro e he
  by_cases he' : d ∣ e
  · by_cases h : e = d
    · subst e
      rw [ite_eq_left rfl]
      have h₁ : term b a (N ∅) d =
          ∑ I ∈ d.primeFactors.powerset, if I=∅ then term b a (N I) d else 0 := by
        rw [sum_ite_eq',ite_eq_left (mem_powerset.mpr (empty_subset _))]
      rw [h₁,← sum_add_distrib]
      apply sum_congr rfl
      intro I _
      by_cases hi : I = ∅ <;> simp [remainder,hi,sign]
    simp [remainder,he',h]
  have hne : e ≠ d := by rintro rfl;exact he' dvd_rfl
  have hp : 0 < e := Nat.pos_of_ne_zero (fun hz => he' (by simp [hz]))
  simp only [remainder,he',false_and,ite_false,mul_zero,sum_const_zero,hne,add_zero]
  exact cancel b d s (d-h) e a N hd he' (fun I hi => fit_down (hn I hi)
    (Nat.dvd_factorial hp (mem_range.mp he).le))

end SparseLambert
