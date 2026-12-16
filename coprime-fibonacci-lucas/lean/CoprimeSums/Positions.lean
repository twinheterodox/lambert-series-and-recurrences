module

public import CoprimeSums.World

@[expose] public section
noncomputable section
namespace CoprimeSums
open Finset

open Sieve
namespace World

variable (w : World)

abbrev Label := ℕ × Bool × Bool

def labels := Icc 1 w.D ×ˢ (univ : Finset Bool) ×ˢ (univ : Finset Bool)

def shift (i : Label) := if i.2.1 then w.H / i.1 else 0

def point (N : ℕ) (i : Label) (j : ℕ) :=
  let c := N / i.1 + w.shift i
  if i.2.2 then c+j else c-j

def offset (b : ℕ) (i : Label) (j : ℕ) :=
  let c := b + i.1 * w.shift i
  if i.2.2 then c+i.1*j else c-i.1*j

theorem label_num : #w.labels ≤ 4*w.H := by
  simp only [labels,card_product,Nat.card_Icc,Nat.add_sub_cancel,card_univ,Fintype.card_bool]
  have := w.hd
  omega

theorem mem_labels {i : Label} : i ∈ w.labels ↔ 1 ≤ i.1 ∧ i.1 ≤ w.D := by
  simp [labels]

theorem label_dvd {i : Label} (h : i ∈ w.labels) : i.1 ∣ w.Q := by
  obtain ⟨hp,hl⟩ := w.mem_labels.mp h
  exact dvd_mul_of_dvd_left (dvd_pow (Nat.dvd_factorial hp hl) (by decide : (2:ℕ) ≠ 0)) _

theorem sizes : 1 < w.Z ∧ w.H ≤ w.Z ∧ w.D ≤ w.Z := by
  obtain ⟨hx,hy,hz⟩ := w.bands.order
  have := w.bands.hx
  have := w.hd
  omega

theorem offset_eq {b t j : ℕ} {i : Label} (h : i ∈ w.labels)
    (hb : w.Z^2 ≤ b) (hd : i.1 ∣ b) (hj : j < w.Z) :
    w.offset b i j + w.Q*t = i.1 * w.point (b+w.Q*t) i j := by
  have ht : i.1 ∣ b+w.Q*t := dvd_add hd (dvd_mul_of_dvd_left (w.label_dvd h) _)
  have hs : i.1*j ≤ b := (Nat.mul_le_mul ((w.mem_labels.mp h).2.trans w.sizes.2.2) hj.le).trans
    (by rw [← sq]; exact hb)
  simp only [offset,point]
  split
  · rw [Nat.mul_add, Nat.mul_add,Nat.mul_div_cancel' ht]
    omega
  · rw [Nat.mul_sub, Nat.mul_add,Nat.mul_div_cancel' ht]
    omega

theorem point_pos {N j : ℕ} {i : Label} (h : i ∈ w.labels) (hn : w.Z^2 ≤ N) (hj : j < w.Z) :
    0 < w.point N i j := by
  obtain ⟨hp,hl⟩ := w.mem_labels.mp h
  have ht : w.Z ≤ N / i.1 := (Nat.le_div_iff_mul_le hp).mpr
    ((Nat.mul_le_mul_left _ (hl.trans w.sizes.2.2)).trans (by rw [← sq]; exact hn))
  simp only [point]
  split <;> omega

theorem point_le (N j : ℕ) (i : Label) :
    w.point N i j ≤ N + w.H + j := by
  have h1 := Nat.div_le_self N i.1
  have h2 := Nat.div_le_self w.H i.1
  simp only [point,shift]
  split_ifs <;> omega

theorem range_bound {b t : ℕ} (hb : b < 2*w.Z^2) (ht : t < w.Z^2) :
    b + w.Q*t + w.H + w.Z ≤ w.Z^5 := by
  obtain ⟨hz,hh,_⟩ := w.sizes
  have hs := Nat.mul_le_mul w.qle ht.le
  have h0 : 2*w.Z ≤ w.Z^2 := by nlinarith
  have h1 : 2*w.Z^2 ≤ w.Z^3 := by nlinarith [Nat.mul_le_mul_right w.Z h0]
  have h2 : 4*w.Z^3 ≤ w.Z^5 := by
    rw [show (5:ℕ)=2+3 by decide,pow_add]
    exact Nat.mul_le_mul_right _ (by nlinarith)
  rw [← pow_succ',show (2:ℕ)+1=3 by decide] at hs
  omega

end World
end CoprimeSums
