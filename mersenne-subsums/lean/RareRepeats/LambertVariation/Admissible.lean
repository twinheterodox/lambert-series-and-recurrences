module

public import RareRepeats.LambertVariation.Frame

@[expose] public section
noncomputable section
namespace LambertVariation.Congruence
open Sieve
open Finset Real
open scoped Classical

variable {a N K H Z t i j n r p : ℕ} {U : Layout a N K H Z} {V : Assignment U.tab Z t}

namespace Frame
open Regime
variable (J : Frame U V)

def hit (r : ℕ) (E : Finset ℕ) (n : ℕ) :=
  ∃ i ∈ U.tab.rows, ∃ p ∈ E, p ∈ ((n+U.tab.s i (K+1))/
    (r+U.tab.s i (K+1)).gcd (U.W V)).primeFactors

theorem chance (hr : U.Placed V r) (E : Finset ℕ) :
    (J.draw r).Loss (hit (U:=U) (V:=V) r E) (N*(E.card*(5*exp (-J.cut)))) := by
  have ht := J.ht
  have hp := U.hN
  have hH := U.high
  have h0 : J.cut ≤ (J.draw r).t := div_le_self (by change 0 ≤ J.τ;linarith)
    (one_le_pow₀ (by exact_mod_cast (Nat.mul_pos hp (show 0 < H by omega))))
  have each (i) (hi : i ∈ U.tab.rows) (p : ℕ) (_ : p ∈ E) :
      (J.draw r).Loss (fun n => p ∈ ((n+U.tab.s i (K+1))/
        (r+U.tab.s i (K+1)).gcd (U.W V)).primeFactors) (5*exp (-J.cut)) := by
    refine (J.draw r).escaped rfl h0 ?_
    exact fun n hn hm => J.later hr hi (mem_Icc.mpr ⟨by omega,hH⟩) hn
      (Nat.prime_of_mem_primeFactors hm) (Nat.dvd_of_mem_primeFactors hm)
  refine (Sample.loss_list (fun i hi => Sample.loss_list (each i hi))).weaken ?_
  gcongr
  exact U.few

structure Good (r : ℕ) (E : Finset ℕ) (n : ℕ) : Prop where
  picked : n ∈ (J.draw r).pool
  stable : ¬J.P.Excess r n
  quiet : ¬J.P.failed r n
  away : ¬hit (U:=U) (V:=V) r E n

theorem choose (hr : U.Placed V r) (E : Finset ℕ)
    (hc : N*(E.card*(5*exp (-J.cut))) ≤ 1/8) {bad : ℕ → Prop}
    (hl : (J.draw r).Loss bad (1/8)) :
    ∃ n, J.Good r E n ∧ ¬bad n := by
  have hx := J.P.excess r (fun _ hi _ hj _ hn => J.size hi hj hn)
  have hy := J.P.failure r (fun _ hi _ hj _ hn => J.size hi hj hn)
  obtain ⟨n,hn,he⟩ := (((hx.union hy).union ((J.chance hr E).weaken hc)).union hl).avoid
    (by norm_num)
  simp only [not_or] at he
  exact ⟨n,⟨hn,he.1.1.1,he.1.1.2,he.1.2⟩,he.2⟩

variable {E : Finset ℕ} {R : Regime} {x k v : ℕ}

theorem permitted (hr : U.Placed V r) (hi : i ∈ U.tab.rows) (hg : J.Good r E n)
    (hv : V.v i = v) (hs : Suitable E (R.low x) v)
    (hl : R.low x ≤ J.cut) (hu : ∀ z ≤ 100000*J.τ, R.room x k z) :
    R.ready x k E (v*(J.Y hi).rest r n (K+1)) := by
  let w := (J.Y hi).rest r n (K+1)
  have hd := J.divides hr hi hg.picked
  have he : (J.Y hi).m n+(K+1) = a*v*w := (J.Y hi).quotient hg.picked hd
    (by rw [← hv];exact Layout.signal J.fits hr hi)
  have hw : w ≠ 0 := fun h => by rw [h,mul_zero] at he;omega
  obtain ⟨hv',hd',hp⟩ := hs
  refine ⟨⟨one_lt_mul_of_lt_of_le hv' (show 1 ≤ w by omega),?_⟩,hu _ ?_⟩
  · rw [Nat.primeFactors_mul (by omega) hw]
    refine ⟨disjoint_union_left.mpr ⟨hd',disjoint_left.mpr fun p h1 h2 =>
      hg.away ⟨i,hi,p,h2,h1⟩⟩,fun p h => (mem_union.mp h).elim (hp p) (fun h' => ?_)⟩
    exact lt_of_le_of_lt hl (J.later hr hi (mem_Icc.mpr ⟨by omega,U.high⟩) hg.picked
      (Nat.prime_of_mem_primeFactors h') (Nat.dvd_of_mem_primeFactors h'))
  · have hy := (J.Y hi).identity hd (K+1)
    rw [he] at hy
    have ha : 0 < a := Nat.pos_of_ne_zero fun h => by have h0 := congrArg (fun z => z*v*w) h; simp only [zero_mul] at h0; exact (Nat.ne_of_gt (by omega : 0 < (J.Y hi).m n+(K+1))) (he.trans h0)
    have hp := U.tab.pos i hi
    have hs' : v*w ≤ n+J.P.s i (K+1) := by
      rw [← hy,mul_assoc a v]
      exact (Nat.le_mul_of_pos_left _ ha).trans (Nat.le_mul_of_pos_right _ hp)
    refine (log_le_iff_le_exp ?_).mpr ((Nat.cast_le.mpr hs').trans
      (J.size hi (mem_Icc.mpr ⟨by omega,U.high.trans J.high⟩) hg.picked))
    change (0:ℝ) < ((v*w:ℕ):ℝ)
    positivity

end Frame
end LambertVariation.Congruence
