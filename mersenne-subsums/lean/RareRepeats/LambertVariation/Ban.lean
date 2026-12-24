module

public import RareRepeats.LambertVariation.Average

@[expose] public section
noncomputable section
namespace LambertVariation.Sieve
open Finset Real
open scoped Classical

/-- One shift per row and positive depth. -/
structure Schedule where
  t : ℝ
  R : ℕ
  W : ℕ
  N : ℕ
  rows : Finset ℕ
  H : ℕ
  s : ℕ → ℕ → ℕ
  ht : 1 ≤ t
  hR : exp (65536*t) ≤ R
  hw : 0 < W
  small : (W:ℝ) ≤ exp t
  few : rows.card ≤ N
  pos : 0 < N

namespace Schedule
variable (P : Schedule) {i j p n : ℕ}

def depths (p : ℕ) :=
  (Icc 1 P.H).filter fun j =>
    2*(P.N*j) ≤ p ∧ ((P.N:ℝ)*j)^2*log p ≤ P.t

def forbidden (p : ℕ) :=
  (P.rows ×ˢ P.depths p).image fun x => (p - P.s x.1 x.2 % p)%p

def primes := (Icc 1 ⌊exp P.t⌋₊).filter fun p => Nat.Prime p ∧ P.W.Coprime p

theorem prime_spec (hp : p ∈ P.primes) :
    Nat.Prime p ∧ P.W.Coprime p ∧ log p ≤ P.t := by
  obtain ⟨h1,h2,h3⟩ := mem_filter.mp hp
  exact ⟨h2,h3,(log_le_iff_le_exp (by exact_mod_cast h2.pos)).mpr
    ((show (p:ℝ) ≤ ⌊exp P.t⌋₊ by exact_mod_cast (mem_Icc.mp h1).2).trans
      (Nat.floor_le (exp_pos _).le))⟩

theorem forbidden_size (hp : p ∈ P.primes) :
    2*(P.forbidden p).card ≤ p ∧ ((P.forbidden p).card:ℝ)^2*log p ≤ P.t := by
  have h0 := (P.prime_spec hp).1
  by_cases he : (P.depths p).Nonempty
  · let r := (P.depths p).max' he
    have hs : P.depths p ⊆ Icc 1 r := fun j hj =>
      mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hj).1).1,le_max' _ _ hj⟩
    have hm : r ∈ P.depths p := max'_mem _ _
    obtain ⟨ha,hb⟩ := (mem_filter.mp hm).2
    have hh : (P.forbidden p).card ≤ P.N*r := by
      refine card_image_le.trans ?_
      rw [card_product]
      exact Nat.mul_le_mul P.few ((card_le_card hs).trans (by rw [Nat.card_Icc];omega))
    exact ⟨(Nat.mul_le_mul_left 2 hh).trans ha,
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
        (show ((P.forbidden p).card:ℝ) ≤ P.N*(r:ℝ) by exact_mod_cast hh) 2)
        (log_nonneg (by exact_mod_cast h0.one_le))).trans hb⟩
  · have ht := P.ht
    simp [forbidden,not_nonempty_iff_eq_empty.mp he,show 0 ≤ P.t by linarith]

theorem legal : Legal P.forbidden P.primes 1 P.t := by
  refine ⟨?_,fun _ hp => (P.prime_spec hp).2.2,?_⟩
  · intro p hp
    refine ⟨(P.prime_spec hp).1,?_,(P.forbidden_size hp).1⟩
    intro r hr
    obtain ⟨x,_,rfl⟩ := mem_image.mp hr
    exact mem_range.mpr (Nat.mod_lt _ (P.prime_spec hp).1.pos)
  · intro p hp
    simpa using (P.forbidden_size hp).2

def sample (a : ℕ) : Sample :=
  ⟨P.t,P.R,P.W,a,P.forbidden,P.primes,P.ht,P.hR,P.hw,P.small,
    fun _ hp => (P.prime_spec hp).2.1,P.legal⟩

theorem negative (s : ℕ) (hp : Nat.Prime p) (hd : p ∣ n+s) :
    n%p = (p-s%p)%p := by
  have hh : p-s%p + s ≡ 0 [MOD p] := by
    have h := (Nat.mod_modEq s p).symm.add_left (p-s%p)
    rw [Nat.sub_add_cancel (Nat.mod_lt _ hp.pos).le] at h
    exact h.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _))
  exact Nat.ModEq.add_right_cancel' s ((Nat.modEq_zero_iff_dvd.mpr hd).trans hh.symm)

theorem restriction {a : ℕ} (hn : n ∈ (P.sample a).pool) (hi : i ∈ P.rows)
    (hj : j ∈ Icc 1 P.H) (hp : Nat.Prime p) (hd : p ∣ n+P.s i j) (hw : ¬p ∣ P.W) :
    p ≤ 2*(P.N*j) ∨ P.t/((P.N:ℝ)*j)^2 < log p := by
  by_contra! h
  have h1 : 1 ≤ P.N*j := Nat.mul_pos P.pos (mem_Icc.mp hj).1
  have h2 : (1:ℝ) ≤ P.N*(j:ℝ) := by exact_mod_cast h1
  have ht := P.ht
  have h3 := (le_div_iff₀ (by positivity : 0 < ((P.N:ℝ)*j)^2)).mp h.2
  have h4 : log p ≤ P.t := (le_mul_of_one_le_right
    (log_nonneg (by exact_mod_cast hp.one_le)) (one_le_pow₀ h2)).trans h3
  have h5 : p ∈ P.primes := mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.one_le,Nat.le_floor
    ((log_le_iff_le_exp (by exact_mod_cast hp.pos)).mp h4)⟩,hp,(hp.coprime_iff_not_dvd.mpr hw).symm⟩
  have h6 : j ∈ P.depths p := mem_filter.mpr ⟨hj,h.1.le,by rwa [mul_comm]⟩
  exact (((P.sample a).mem.mp hn).2.2 p h5) (mem_image.mpr
    ⟨(i,j),mem_product.mpr ⟨hi,h6⟩,(negative _ hp hd).symm⟩)

end Schedule
end LambertVariation.Sieve
