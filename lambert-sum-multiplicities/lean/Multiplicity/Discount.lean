module
public import Multiplicity.Bill

@[expose] public section
namespace Multiplicity.Primes
open Finset E257.Sieve Real Filter
noncomputable section

variable {S : Finset ℕ} {i : Row} {W X J e r h j : ℕ} {T : ℝ} {f : ℕ → ℝ}

def Later (W r h : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ i ∈ rows h, ∀ j : ℕ, 2 ≤ j → (fixed W r i j:ℝ) ≤ f j

theorem Sample.charge (s : Sample X W r h J e T S) (hi : i ∈ rows h) (hh : 0 < h)
    (hx : 4*h+1 ≤ X) (hf : Later W r h f) (hj : 2 ≤ j) :
    ∑ x ∈ S, tau (poly i x+j) ≤ bill f j * S.card := by
  have hp : 0 < j := by omega
  have hb := hf i hi j hj
  have hn := (Nat.cast_nonneg _).trans hb
  rw [bill,add_mul]
  rcases le_or_gt j X with hj'|hj'
  · refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    have hs : ∑ x ∈ S, tau (poly i x+j) ≤ f j * ∑ x ∈ S, tau (remPart W i j x) := by
      rw [mul_sum]
      refine sum_le_sum fun x hxx => ?_
      have ha := tau_mul ((poly i x+j).gcd W) (remPart W i j x)
      rw [rem_eq,s.fix i j hxx] at ha
      exact ha.trans (mul_le_mul_of_nonneg_right ((tau_le_self _).trans hb) (tau_nn _))
    refine hs.trans (le_trans (mul_le_mul_of_nonneg_left (s.short hi hh hx hp hj') hn) ?_)
    rw [← mul_assoc,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact (moment_bound (possible_down _ _ _) (60+2)).trans
      (pow_le_pow_left₀ (harm_nn _) (s.harmonic hi hp hb) _)
  · refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    rw [mul_comm,← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun x hxx => (tau_le_self _).trans ?_
    exact_mod_cast s.size hi hh hxx (hx.trans hj'.le) hj'.le (le_refl j)

def fee (p j : ℕ) := tau (p+j+1)*(1/2:ℝ)^j
def cost (p : ℕ) := ∑' j, fee p j
def cap (f : ℕ → ℝ) := ∑' j : ℕ, bill f (j+2)*(1/2:ℝ)^j

theorem fee_nn (p j : ℕ) : 0 ≤ fee p j :=
  mul_nonneg (tau_nn _) (by positivity)

theorem cost_nn (p : ℕ) : 0 ≤ cost p := tsum_nonneg (fee_nn p)

theorem cap_nn (hf : Tame f) : 0 ≤ cap f := tsum_nonneg fun j =>
  mul_nonneg (hf.bill.nn (by omega)) (by positivity)

theorem fees (p : ℕ) : Summable (fee p) := by
  refine Summable.of_nonneg_of_le (fee_nn p) ?_ (weighted ((p:ℝ)+1)).summable
  intro j
  refine mul_le_mul_of_nonneg_right ((tau_le_self _).trans ?_) (by positivity)
  push_cast
  nlinarith

theorem Sample.discount (s : Sample X W r h J e T S) (hi : i ∈ rows h) (hh : 0 < h)
    (hx : 4*h+1 ≤ X) (hf : Later W r h f) (ht : Tame f) :
    ∑ x ∈ S, cost (poly i x+1) ≤ cap f * S.card := by
  let a := fun x => fee (poly i x+1)
  have ha : ∀ x ∈ S, Summable (a x) := fun x _ => fees _
  rw [show (∑ x ∈ S, cost (poly i x+1)) = ∑' j, ∑ x ∈ S, a x j from
    (Summable.tsum_finsetSum ha).symm,cap,← tsum_mul_right]
  refine Summable.tsum_le_tsum (fun j => ?_) (summable_sum ha)
    (ht.bill.sum.mul_right _)
  simp only [a,fee,show ∀ n : ℕ, n+1+j+1 = n+(j+2) from fun n => by omega,← sum_mul]
  rw [mul_right_comm (bill _ _)]
  exact mul_le_mul_of_nonneg_right (s.charge hi hh hx hf (by omega)) (by positivity)

end
end Multiplicity.Primes
