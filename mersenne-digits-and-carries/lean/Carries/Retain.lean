module
public import Carries.VisitMean
public import Carries.RandomCount
public import Carries.Miss

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory Pool
open scoped Classical

variable {h : Cut → ℕ} {D E B : ℕ} {g : Finset ℕ}

def narrow (E : ℕ) (k : Cut → ℕ) := ∀ a, a ∣ E → 2*k (a:ℕ) ≤ a

lemma narrow.width (hh : narrow E h) (he : 0 < E) (d : ℕ) :
    0 ≤ radius E h d ∧ 2*d*radius E h d ≤ 1 := by
  unfold radius
  split
  · rename_i ha
    refine ⟨by positivity,?_⟩
    rw [← mul_div_assoc,div_le_iff₀ (by positivity),one_mul,mul_comm 2,mul_assoc]
    exact_mod_cast (Nat.mul_le_mul_left d (hh (E/d) (Nat.div_dvd_of_dvd ha))).trans_eq
      (Nat.mul_div_cancel' ha)
  simp

def retain (g : Finset ℕ) (h : Cut → ℕ) (u : Cut) := if ∃ p ∈ g, Hits p u then h u else 0

lemma retain_le (g h u) : retain g h u ≤ h u := by unfold retain; split <;> simp

lemma Val.retain (hh : Val D h) (hd : D ∣ E) (hg : span g ∣ E) :
    Val E (Carries.retain g h) := by
  intro u v he
  have eq : (∃ p ∈ g, Hits p u) ↔ ∃ p ∈ g, Hits p v :=
    exists_congr fun p => and_congr_right fun hp => he p ((size_span g p hp).trans hg)
  unfold Carries.retain
  simp only [eq,hh.mul hd he]

lemma retain_narrow (he : 0 < E) (ha : Above (2*B) g) (hb : ∀ u, h u ≤ B) :
    narrow E (retain g h) := by
  intro a hdiv
  unfold retain
  split
  · rename_i ht
    obtain ⟨p,hp,hr⟩ := ht
    have hp' := ha p hp
    have hd := (hits_nat (by omega : 0 < p) a).mp hr
    have := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hdiv he) hd
    have := hb a
    omega
  simp

lemma retain_loss (hh : Val D h) (hd : 0 < D) (hb : ∀ u, h u ≤ B)
    (hg : primeSet g) :
    (∫ u, (h u : ℝ) ∂μ) - (∫ u, (retain g h u : ℝ) ∂μ) ≤ B*Real.exp (-mass g) := by
  let f := fun u => if ∃ p ∈ g, Hits p u then (0:ℝ) else 1
  have hs := span_pos hg
  have hc : Cyl (span g) f := by
    intro u v he
    have eq : (∃ p ∈ g, Hits p u) ↔ ∃ p ∈ g, Hits p v :=
      exists_congr fun p => and_congr_right fun hp =>
        Iff.of_eq (hits_cyl p (he.mono hs (size_span g p hp)))
    unfold f
    simp only [eq]
  have he : (fun i : ℕ => f (↑(i+1:ℕ))) = miss g := by
    funext i
    have eq : (∃ p ∈ g, Hits p ↑(i+1:ℕ)) ↔ ∃ p ∈ g, p ∣ i+1 :=
      exists_congr fun p => and_congr_right fun hp => hits_nat (hg p hp).pos _
    unfold f miss
    simp only [eq]
  have hl : (∫ u, f u ∂μ) ≤ Real.exp (-mass g) := by
    rw [sample_integral hc hs,he]
    exact rare hg hs dvd_rfl
  have hm : 0 < D * span g := by positivity
  have hr := (hh.retain (dvd_mul_right D (span g)) (dvd_mul_left (span g) D)).cyl hm
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg B))
  rw [← integral_sub (cyl_int (hh.cyl hd).real hd) (cyl_int hr.real hm),← integral_const_mul]
  refine integral_mono ((cyl_int (hh.cyl hd).real hd).sub (cyl_int hr.real hm))
    ((cyl_int hc hs).const_mul _) fun u => ?_
  change (h u : ℝ) - ↑(retain g h u) ≤ B*f u
  unfold retain f
  split <;> simp [hb]

end Carries
