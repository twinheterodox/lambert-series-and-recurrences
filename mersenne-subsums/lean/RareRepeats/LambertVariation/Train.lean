module

public import RareRepeats.LambertVariation.Drivers

@[expose] public section
noncomputable section
namespace LambertVariation.Congruence
open Finset Real
open scoped Classical

structure Train (K L : ℕ) where
  m : ℕ → ℕ
  pos : ∀ i ∈ Icc 1 K, 0 < m i
  far : ∀ i ∈ Icc 1 K, Far L (m i)
  pair : ∀ i ∈ Icc 1 K, ∀ j ∈ Icc 1 K, i ≠ j → (m i).Coprime (m j)

namespace Train
variable {K L j a α s : ℕ} (T : Train K L)

def size := ∏ i ∈ Icc 1 K, T.m i

theorem positive : 0 < T.size := prod_pos T.pos

theorem part {i : ℕ} (hi : i ∈ Icc 1 K) : T.m i ∣ T.size :=
  dvd_prod_of_mem _ hi

def aligned (a α : ℕ) := ∀ i ∈ Icc 1 K, a+α*i ≡ T.m i [MOD (T.m i)^2]

theorem align (α : ℕ) : ∃ a, T.aligned a α :=
  merge T.pos T.pair (α * ·) T.m

theorem transfer {x : ℕ} (ha : T.aligned a α) (hx : x ≡ a [MOD T.size^2]) :
    T.aligned x α :=
  fun i hi => (((hx.of_dvd (pow_dvd_pow_of_dvd (T.part hi) 2))).add_right _).trans (ha i hi)

def step (j : ℕ) := if j ∈ Icc 1 K then T.m j else 1

theorem steps (j : ℕ) : T.step j ∣ T.size := by
  unfold step
  split
  · exact T.part (by assumption)
  · exact one_dvd _

theorem early (hK : K ≤ L) (hj : j ≤ L) (hc : α.Coprime T.size)
    (ha : T.aligned a α) (hs : s ≡ α*j [MOD T.size^2]) :
    (a+s).gcd (T.size^2) = T.step j := by
  rw [size,prod_gcd T.pair]
  have miss' (i) (hi : i ∈ Icc 1 K) (hne : i ≠ j) : (a+s).gcd ((T.m i)^2) = 1 :=
    miss (T.far i hi) hj ((mem_Icc.mp hi).2.trans hK) hne.symm
      (hc.of_dvd_right (T.part hi)) (ha i hi)
      (hs.of_dvd (pow_dvd_pow_of_dvd (T.part hi) 2))
  rw [step]
  split
  · rename_i h
    rw [prod_eq_single_of_mem j h miss']
    exact hit (ha j h) (hs.of_dvd (pow_dvd_pow_of_dvd (T.part h) 2))
  · rename_i h
    exact prod_eq_one fun i hi => miss' i hi (by rintro rfl;contradiction)

theorem late (hj : K < j) (hc : α.Coprime T.size)
    (ha : T.aligned a α) (hs : s ≡ α*j [MOD T.size^2]) :
    (a+s).gcd (T.size^2) ≤ (j+1)^(2*K) := by
  rw [size,prod_gcd T.pair,pow_mul]
  have he : (∏ _i ∈ Icc 1 K, (j+1)^2) = ((j+1)^2)^K := by
    simp [Nat.card_Icc]
  rw [← he]
  refine prod_le_prod ?_
  intro i hi
  have hl := ((mem_Icc.mp hi).2.trans_lt hj)
  have hd := lag hl (hc.of_dvd_right (T.part hi)) (ha i hi)
    (hs.of_dvd (pow_dvd_pow_of_dvd (T.part hi) 2))
  exact (Nat.le_of_dvd (pow_pos (by omega : 0 < j-i) 2) hd).trans
    (Nat.pow_le_pow_left (by omega) 2)

end Train
end LambertVariation.Congruence
