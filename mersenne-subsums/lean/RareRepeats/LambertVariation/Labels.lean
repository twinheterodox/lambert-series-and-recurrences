module

public import RareRepeats.LambertVariation.Train

@[expose] public section
noncomputable section
namespace LambertVariation.Congruence
open Finset Real
open scoped Classical

structure Labels (K H : ℕ) where
  rows : Finset ℕ
  p : ℕ → ℕ
  base : ℕ → ℕ
  pos : ∀ i ∈ rows, 0 < p i
  large : ∀ i ∈ rows, Far H (p i)
  pair : ∀ i ∈ rows, ∀ k ∈ rows, i ≠ k → (p i).Coprime (p k)
  near : ∀ i ∈ rows, ∀ k ∈ rows, ∀ j ∈ Icc 1 H, ∀ q : ℕ, Nat.Prime q → q ∣ p k →
    base i + j*p i ≤ base k + j*p k + (q-1) ∧
    base k + j*p k ≤ base i + j*p i + (q-1)
  alone : ∀ i ∈ rows, ∀ k ∈ rows, ∀ j ∈ Icc (K+1) H,
    base i + j*p i = base k + j*p k → i=k
  cost : ∀ i ∈ rows, (p i).divisors.card ≤ 2

namespace Labels
variable {K H a i k j : ℕ} (T : Labels K H)

def s (i j : ℕ) := T.base i + j*T.p i

def size := ∏ i ∈ T.rows, T.p i

theorem positive : 0 < T.size := prod_pos T.pos

theorem part (hi : i ∈ T.rows) : T.p i ∣ T.size := dvd_prod_of_mem _ hi

def aligned (a : ℕ) := ∀ i ∈ T.rows, a+T.base i ≡ 0 [MOD (T.p i)^2]

theorem align : ∃ a, T.aligned a := merge T.pos T.pair T.base (fun _ => 0)

theorem transfer {x : ℕ} (ha : T.aligned a) (hx : x ≡ a [MOD T.size^2]) : T.aligned x :=
  fun i hi => ((hx.of_dvd (pow_dvd_pow_of_dvd (T.part hi) 2)).add_right _).trans (ha i hi)

theorem exact_row (ha : T.aligned a) (hi : i ∈ T.rows) (j : ℕ) :
    a+T.s i j ≡ j*T.p i [MOD (T.p i)^2] := by
  rw [s,← add_assoc]
  simpa only [zero_add] using (ha i hi).add_right (j*T.p i)

theorem divides (ha : T.aligned a) (hi : i ∈ T.rows) (j : ℕ) : T.p i ∣ a+T.s i j :=
  Nat.modEq_zero_iff_dvd.mp (((T.exact_row ha hi j).of_dvd
    (dvd_pow_self _ (by decide : 2 ≠ 0))).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_left _ _)))

theorem share (ha : T.aligned a) (hi : i ∈ T.rows) (hk : k ∈ T.rows)
    (hj : j ∈ Icc 1 H) :
    (a+T.s i j).gcd ((T.p k)^2) = if T.s k j = T.s i j then T.p k else 1 := by
  split
  · rename_i he
    rw [← he,(T.exact_row ha hk j).gcd_eq]
    exact Nat.gcd_mul_of_coprime_of_dvd (((T.large _ hk).unit
      (mem_Icc.mp hj).1 (mem_Icc.mp hj).2).pow_right 2)
      (dvd_pow_self _ (by decide : 2 ≠ 0))
  · rename_i he
    apply Nat.coprime_iff_gcd_eq_one.mp
    apply Nat.Coprime.pow_right
    apply Nat.coprime_of_dvd
    intro q hp hd hv
    have hh := T.near i hi k hk j hj q hp hv
    have h1 := hv.trans (T.divides ha hk j)
    have h2 := Nat.ModEq.add_left_cancel' a ((Nat.modEq_zero_iff_dvd.mpr h1).trans
      (Nat.modEq_zero_iff_dvd.mpr hd).symm)
    have h3 : Far (q-1) q := by
      intro p hp' hv'
      rw [(Nat.prime_dvd_prime_iff_eq hp' hp).mp hv']
      have := hp.pos
      omega
    exact he (h3.separate hh.2 hh.1 hp (dvd_refl _) h2)

def group (i j : ℕ) := T.rows.filter fun k => T.s k j = T.s i j

def total (i j : ℕ) := ∏ k ∈ T.group i j, T.p k

theorem early (ha : T.aligned a) (hi : i ∈ T.rows) (hj : j ∈ Icc 1 H) :
    (a+T.s i j).gcd (T.size^2) = T.total i j := by
  rw [size,prod_gcd T.pair,total,group,prod_filter]
  exact prod_congr rfl fun _ hk => T.share ha hi hk hj

theorem single (hi : i ∈ T.rows) (hj : j ∈ Icc (K+1) H) : T.total i j = T.p i := by
  have hh : T.group i j = {i} := by
    ext k
    rw [group,mem_filter,mem_singleton]
    exact ⟨fun h => T.alone k h.1 i hi j hj h.2,fun h => by subst k;exact ⟨hi,rfl⟩⟩
  rw [total,hh,prod_singleton]

theorem root (i j : ℕ) : T.total i j ∣ T.size :=
  prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)

end Labels
end LambertVariation.Congruence
