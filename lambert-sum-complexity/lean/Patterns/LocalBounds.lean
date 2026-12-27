module
public import Patterns.Local

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

namespace Switch
open E257.CRT
variable {p k D j R n v t : ℕ}

def obstacle (t : ℕ) := t * (1+2*t) * (1+3*t)

theorem Fits.late (h : Fits p D n k v) (hp : p.Prime) (ht : 0 < t) :
    let g := Nat.gcd (n+(k+t)) (p^D)
    g ≤ (t+2)^2 ∧ (g ≠ 1 → p ∣ obstacle t) := by
  let g := Nat.gcd (n+(k+t)) (p^D)
  have hg : g ∣ p^v + den p v * t := by
    have he : den p v * (n+(k+t)) ≡ p^v + den p v * t [MOD p^D] := by
      rw [← add_assoc,mul_add]
      exact Nat.ModEq.add_right _ h
    exact Nat.modEq_zero_iff_dvd.mp ((he.symm.of_dvd (Nat.gcd_dvd_right _ _)).trans
      (Nat.modEq_zero_iff_dvd.mpr ((Nat.gcd_dvd_left _ _).trans (dvd_mul_left _ _))))
  have hh := den_spec hp v
  constructor
  · by_cases hle : p^v ≤ t
    · have h1 := Nat.le_of_dvd (show 0 < p^v + den p v*t from
        Nat.add_pos_left (pow_pos hp.pos _) _) hg
      exact h1.trans (by nlinarith [hh.2.2])
    · have hc : g ∣ p^v := by
        obtain ⟨a,_,ha⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right (n+(k+t)) (p^D))
        change Nat.gcd _ _ ∣ _
        rw [ha]
        apply pow_dvd_pow
        by_contra! ha'
        have h2 : p^v ∣ g := by unfold g; rw [ha]; exact pow_dvd_pow p ha'.le
        have h3 := (Nat.dvd_add_right (dvd_refl (p^v))).mp (h2.trans hg)
        exact hle (Nat.le_of_dvd ht ((hh.1.pow_left v).dvd_of_dvd_mul_left h3))
      have h4 : g ∣ t := ((hh.1.pow_left v).of_dvd_left hc).dvd_of_dvd_mul_left
        ((Nat.dvd_add_right hc).mp hg)
      exact (Nat.le_of_dvd ht h4).trans (by nlinarith)
  · intro hg'
    obtain ⟨a,_,ha⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right (n+(k+t)) (p^D))
    have h1 : p ∣ g := by unfold g; rw [ha]; exact dvd_pow_self _ (by rintro rfl; simp [ha] at hg')
    have h2 := h1.trans hg
    unfold obstacle
    by_cases hv0 : v = 0
    · subst v
      by_cases hp2 : p = 2
      · simp only [den,hp2,and_self,ite_true,pow_zero] at h2
        subst p
        exact h2.trans (dvd_mul_left _ _)
      · simp only [den,hp2,and_false,ite_false,pow_zero] at h2
        exact (dvd_mul_of_dvd_right h2 t).trans (dvd_mul_right _ _)
    · have h3 := (Nat.dvd_add_right (dvd_pow_self p hv0)).mp h2
      exact ((hh.1.dvd_of_dvd_mul_left h3).trans (dvd_mul_right _ _)).trans (dvd_mul_right _ _)

theorem Fits.compare {n' : ℕ} (h : Fits p D n k v) (h' : Fits p D n' k (v-1))
    (hp : p.Prime) (hv : v ≤ D) (hj : j ≤ R) (hk : k ≤ R) (hjk : j ≠ k)
    (hbig : (4*R+3)^2 < p^v) :
    Nat.gcd (n+j) (p^D) = Nat.gcd (n'+j) (p^D) := by
  by_cases h1 : v ≤ 1
  · have h2 := (Nat.pow_le_pow_right hp.pos h1)
    rw [pow_one] at h2
    have h3 : 4*R+3 < p := by nlinarith
    have he : v = 1 := by
      by_contra! hn
      rw [show v = 0 by omega,pow_zero] at hbig
      nlinarith
    have h4 : Nat.gcd (n+j) (p^D) = 1 := by
      have hd : p ∣ n+k := (dvd_pow_self p (by omega : v ≠ 0)).trans
        (by rw [← h.center hp hv]; exact Nat.gcd_dvd_left _ _)
      rw [large_off (v:=1) (by simpa using hd) hp (by omega) hjk (by rw [pow_one]; omega)
        (by rw [pow_one]; omega),pow_one]
      apply Nat.Coprime.gcd_eq_one
      apply Nat.Coprime.symm
      rw [hp.coprime_iff_not_dvd]
      intro hn
      have ha := (Nat.modEq_zero_iff_dvd.mpr hn).trans (Nat.modEq_zero_iff_dvd.mpr hd).symm
      have hb := Nat.ModEq.add_left_cancel' n ha
      exact hjk (by simpa only [Nat.ModEq,Nat.mod_eq_of_lt (by omega : j < p),
        Nat.mod_eq_of_lt (by omega : k < p)] using hb)
    rw [show v-1 = 0 by omega] at h'
    rw [h4,h'.absent hp (by omega) (by omega) (by omega)]
  · have hh : p^v ≤ (p^(v-1))^2 := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right hp.pos (by omega)
    have h2 : 4*R+3 < p^(v-1) := by exact lt_of_not_ge fun h0 => hbig.not_ge (hh.trans (Nat.pow_le_pow_left h0 2))
    exact compare_large h h' hp hv (by omega) (by omega) hjk (by omega) (by omega)

end Switch

end Patterns
