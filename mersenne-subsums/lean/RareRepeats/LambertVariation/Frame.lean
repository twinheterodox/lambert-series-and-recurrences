module

public import RareRepeats.LambertVariation.Late

@[expose] public section
noncomputable section
namespace LambertVariation.Congruence
open Sieve
open Finset Real
open scoped Classical

variable {a N K H Z t i j n r p : ℕ} {U : Layout a N K H Z} {V : Assignment U.tab Z t}

structure Frame (U : Layout a N K H Z) (V : Assignment U.tab Z t) where
  τ : ℝ
  ht : 1 ≤ τ
  fits : U.fits V
  small : (U.W V : ℝ) ≤ exp τ
  high : H ≤ Sieve.length τ
  short : ∀ i ∈ U.tab.rows, U.tab.base i ≤ Sieve.length τ

namespace Frame
variable (J : Frame U V)

def P : Schedule :=
  ⟨J.τ,Sieve.length J.τ,U.W V,N,U.tab.rows,Sieve.length J.τ,U.tab.s,
    J.ht,length_lb _,U.pos V,J.small,U.few,U.hN⟩

def Y (hi : i ∈ U.tab.rows) : Row J.P i :=
  ⟨hi,U.tab.p i,U.tab.base i,U.tab.pos i hi,J.short i hi,fun _ => rfl⟩

abbrev draw (r : ℕ) := J.P.sample r

theorem label_le (hi : i ∈ U.tab.rows) : (U.tab.p i:ℝ) ≤ exp J.τ := by
  refine le_trans ?_ J.small
  exact_mod_cast Nat.le_of_dvd (U.pos V) ((U.tab.part hi).trans
    ((dvd_mul_left _ _).trans ((dvd_mul_right _ _).trans (dvd_pow_self _ (by decide : 2 ≠ 0)))))

theorem size (hi : i ∈ U.tab.rows) (hj : j ∈ Icc 1 J.P.H)
    (hn : n ∈ (J.draw r).pool) : ((n+J.P.s i j:ℕ):ℝ) ≤ exp (100000*J.τ) := by
  have ht := J.ht
  have hn' : n < Sieve.length J.τ := ((J.draw r).mem.mp hn).1
  have hb := J.short i hi
  have hj' : j ≤ Sieve.length J.τ := (mem_Icc.mp hj).2
  have hp := U.tab.pos i hi
  have h : n+J.P.s i j ≤ 4*Sieve.length J.τ*U.tab.p i := by
    change n+(U.tab.base i+j*U.tab.p i) ≤ _
    nlinarith [Nat.mul_le_mul_right (U.tab.p i) hj']
  have h1 : (Sieve.length J.τ:ℝ) ≤ 2*exp (65536*J.τ) := by
    unfold Sieve.length
    linarith [Nat.ceil_lt_add_one (exp_pos (65536*J.τ)).le,
      one_le_exp_iff.mpr (show 0 ≤ 65536*J.τ by linarith)]
  have h2 : 8 ≤ exp (34463*J.τ) := by linarith [add_one_le_exp (34463*J.τ)]
  refine le_trans (by exact_mod_cast h :
    ((n+J.P.s i j:ℕ):ℝ) ≤ 4*(Sieve.length J.τ:ℝ)*U.tab.p i) ?_
  rw [show 100000*J.τ=34463*J.τ+65536*J.τ+J.τ by ring,exp_add,exp_add]
  exact mul_le_mul (by nlinarith [exp_pos (65536*J.τ)]) (J.label_le hi)
    (by positivity) (by positivity)

theorem smooth (hr : U.Placed V r) (hi : i ∈ U.tab.rows) (hj : j ∈ Icc 1 H) :
    J.P.smooth r i j := fun _ hn =>
  (Layout.guarded J.fits hr hi hj).clean ((J.draw r).gcd_at hn _) (U.pos V)

theorem divides (hr : U.Placed V r) (hi : i ∈ U.tab.rows) (hn : n ∈ (J.draw r).pool) :
    U.tab.p i ∣ n+U.tab.base i := by
  have h := (hr.transfer ((J.draw r).mem.mp hn).2.1).labels i hi
  exact (dvd_pow_self _ (by decide : 2 ≠ 0)).trans (Nat.modEq_zero_iff_dvd.mp h)

def cut := J.τ/((N:ℝ)*H)^2

theorem later (hr : U.Placed V r) (hi : i ∈ U.tab.rows) (hj : j ∈ Icc 1 H)
    (hn : n ∈ (J.draw r).pool) (hp : Nat.Prime p) (hd : p ∣ (J.Y hi).rest r n j) :
    J.cut < log p := by
  have hw := (J.smooth hr hi hj n hn).symm
  have hw' := (hp.coprime_iff_not_dvd.mp (hw.of_dvd_right hd).symm)
  have hd' : p ∣ n+J.P.s i j := hd.trans (Nat.div_dvd_of_dvd (by
    change (r+J.P.s i j).gcd J.P.W ∣ n+J.P.s i j
    have he : (n+J.P.s i j).gcd J.P.W = (r+J.P.s i j).gcd J.P.W :=
      (J.draw r).gcd_at hn _
    rw [← he]
    exact Nat.gcd_dvd_left _ _))
  obtain ⟨h1,h2⟩ := mem_Icc.mp hj
  rcases J.P.restriction hn hi (mem_Icc.mpr ⟨h1,h2.trans J.high⟩) hp hd' hw' with hl | hl
  · have hu : p ≤ width a N (K+1) H := by
      change p ≤ 2*(N*j) at hl
      unfold width
      nlinarith
    exact (hw' ((Nat.dvd_factorial hp.pos hu).trans ((dvd_mul_right _ _).trans
      ((dvd_mul_right _ _).trans ((dvd_mul_right _ _).trans
        (dvd_pow_self _ (by decide : 2 ≠ 0))))))).elim
  · have ht := J.ht
    have hN := U.hN
    exact lt_of_le_of_lt (div_le_div_of_nonneg_left (by linarith : 0 ≤ J.τ)
      (by positivity : 0 < ((N:ℝ)*j)^2) (by gcongr)) hl

end Frame
end LambertVariation.Congruence
