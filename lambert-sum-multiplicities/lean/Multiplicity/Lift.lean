module
public import Multiplicity.Sample

@[expose] public section
namespace Multiplicity.Primes
open Finset E257.Sieve
noncomputable section

def remPart (W : ℕ) (i : Row) (j x : ℕ) :=
  (poly i x+j) / (poly i x+j).gcd W

variable {i : Row} {W x y z j d t u a b : ℕ}

theorem rem_eq (W : ℕ) (i : Row) (j x : ℕ) :
    (poly i x+j).gcd W * remPart W i j x = poly i x+j :=
  Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)

theorem rem_dvd (W : ℕ) (i : Row) (j x : ℕ) : remPart W i j x ∣ poly i x+j :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)

theorem diff_dvd (hw : 0 < W) (hx : d ∣ remPart W i j x)
    (hy : d ∣ remPart W i j y) (ht : x = y+W*t) : d ∣ (j*t)*(x+y) := by
  let g := (poly i y+j).gcd W
  have hmod : x ≡ y [MOD W] := by rw [ht]; simp [Nat.ModEq]
  have he : poly i x+j = poly i y+j + W*(i.1*t*(if i.2 then x+y else 1)) := by
    unfold poly
    rw [ht]
    split <;> ring
  have hg : (poly i x+j).gcd W = g := ((poly_mod i hmod).add_right j).gcd_eq
  have hg0 : 0 < g := Nat.gcd_pos_of_pos_right _ hw
  have hm : d.Coprime (W/g) := (Nat.coprime_div_gcd_div_gcd hg0).of_dvd_left hy
  have h₁ : g*d ∣ poly i x+j := by
    rw [← hg]
    exact (Nat.mul_dvd_mul_left _ hx).trans (dvd_of_eq (rem_eq W i j x))
  have h₂ : g*d ∣ poly i y+j := by
    exact (Nat.mul_dvd_mul_left g hy).trans (dvd_of_eq (rem_eq W i j y))
  rw [he] at h₁
  have h₃ := (Nat.dvd_add_iff_right h₂).mpr h₁
  have h₄ : d ∣ i.1*t*(if i.2 then x+y else 1) := by
    apply hm.dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left hg0
    rw [← mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
    exact h₃
  have h₅ : d ∣ i.1*t*(x+y) := by
    split at h₄
    · exact h₄
    · rw [mul_one] at h₄; exact dvd_mul_of_dvd_left h₄ _
  have h₆ : d ∣ poly i y*t*(x+y) := by
    unfold poly
    rw [show ∀ a : ℕ, i.1*a*t*(x+y) = i.1*t*(x+y)*a by intro; ring]
    exact dvd_mul_of_dvd_left h₅ _
  apply (Nat.dvd_add_iff_right h₆).mpr
  rw [← add_mul,← add_mul]
  exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (hy.trans (rem_dvd _ _ _ _)) _) _

def bucket (W y d x : ℕ) := d.gcd ((x-y)/W)

theorem bucket_data (hd : 0 < d) (hw : 0 < W) (hy : d ∣ remPart W i j y)
    (hx : d ∣ remPart W i j x) (hm : y ≡ x [MOD W]) (hyx : y ≤ x)
    (ha : a = bucket W y d x) :
    ∃ v : ℕ, x = y + W*a*v ∧ d/a ∣ j*(x+y) := by
  let t := (x-y)/W
  have ht : x = y + W*t := by
    rw [show W*t = x-y from Nat.mul_div_cancel' ((Nat.modEq_iff_dvd' hyx).mp hm)]
    omega
  have hg : 0 < a := ha.symm ▸ Nat.gcd_pos_of_pos_left _ hd
  have ha₁ : a ∣ t := ha.symm ▸ Nat.gcd_dvd_right _ _
  have ha₂ : a ∣ d := ha.symm ▸ Nat.gcd_dvd_left _ _
  have hc : (d/a).Coprime (t/a) := by
    rw [ha]
    exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ hd)
  refine ⟨t/a,?_,hc.dvd_of_dvd_mul_left ?_⟩
  · rw [mul_assoc W a,Nat.mul_div_cancel' ha₁]
    exact ht
  · apply Nat.dvd_of_mul_dvd_mul_left hg
    rw [← mul_assoc,Nat.mul_div_cancel' ha₂,Nat.mul_div_cancel' ha₁]
    rw [← mul_assoc,mul_comm t j]
    exact diff_dvd hw hx hy ht

theorem same_bucket (hd : 0 < d) (hw : 0 < W) (hc : d.Coprime y)
    (hy : d ∣ remPart W i j y) (hx : d ∣ remPart W i j x) (hz : d ∣ remPart W i j z)
    (hm : y ≡ x [MOD W]) (hn : y ≡ z [MOD W]) (hyx : y ≤ x) (hyz : y ≤ z)
    (he : bucket W y d x = bucket W y d z) :
    2*j*x ≡ 2*j*z [MOD W*d] := by
  let a := bucket W y d x
  let b := d/a
  obtain ⟨v,hv,hx'⟩ := bucket_data hd hw hy hx hm hyx (a:=a) rfl
  obtain ⟨u,hu,hz'⟩ := bucket_data hd hw hy hz hn hyz he
  have ha : a ∣ d := Nat.gcd_dvd_left _ _
  have hab : a*b = d := Nat.mul_div_cancel' ha
  have h2 : j*(x+y)*u ≡ j*(z+y)*v [MOD b] :=
    (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hx' _)).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left hz' _)).symm
  rw [show j*(x+y)*u = (j*y+j*y)*u + j*(W*a*v*u) by rw [hv]; ring,
    show j*(z+y)*v = (j*y+j*y)*v + j*(W*a*v*u) by rw [hu]; ring] at h2
  have h3 : j*y*(2*u) ≡ j*y*(2*v) [MOD b] := by
    apply Nat.ModEq.add_right_cancel' (j*(W*a*v*u))
    convert h2 using 1 <;> ring
  have h4 : j*(2*u) ≡ j*(2*v) [MOD b] := by
    apply Nat.ModEq.cancel_left_of_coprime (hc.of_dvd_left (Nat.div_dvd_of_dvd ha)).gcd_eq_one
    rw [← mul_assoc y j,← mul_assoc y j,mul_comm y j]
    exact h3
  have h5 := h4.symm.mul_left' (W*a)
  rw [mul_assoc W a b,hab] at h5
  convert h5.add_left (2*j*y) using 1
  · rw [hv]; ring
  · rw [hu]; ring

end
end Multiplicity.Primes
