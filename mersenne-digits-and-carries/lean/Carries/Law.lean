module
public import Carries.Means

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open Pool
open scoped Classical
variable {ι G : Type} [Fintype ι] [AddCommGroup G]

structure Law (ι G : Type) [AddCommGroup G] where
  a : ℕ
  pos : 0 < a
  start : ℕ → G
  cycle : Function.Periodic start a
  off : ι → ℕ
  inj : Function.Injective off
  e : ι → G

namespace Law
variable (l : Law ι G) {s t : Finset ℕ} {P X p : ℕ}

def top := univ.sup l.off
def bump (p m : ℕ) : G := ∑ i, if p ∣ m+1+l.off i then l.e i else 0
def vector (s : Finset ℕ) (m : ℕ) := l.start m + ∑ p ∈ s, l.bump p m
def coeff (χ : AddChar G ℂ) (s : Finset ℕ) (m : ℕ) := χ (l.vector s m)
def full (χ : AddChar G ℂ) (s : Finset ℕ) := avg (period l.a s) (l.coeff χ s)

lemma bound (i) : l.off i ≤ l.top := le_sup (f := l.off) (mem_univ i)

lemma bump_periodic (p) : Function.Periodic (l.bump p) p := by
  intro m
  refine sum_congr rfl fun i _ => ?_
  have he : p ∣ m+p+1+l.off i ↔ p ∣ m+1+l.off i := by
    rw [show m+p+1+l.off i = m+1+l.off i+p by omega]
    exact (Nat.dvd_add_iff_left dvd_rfl).symm
  simp only [he]

lemma vector_periodic (s) : Function.Periodic (l.vector s) (period l.a s) := by
  intro m
  have he := l.cycle.nat_mul (span s) m
  simp only [Nat.cast_id] at he
  rw [Nat.mul_comm (span s)] at he
  rw [vector,vector,period,he]
  refine congrArg _ (sum_congr rfl fun p hp => ?_)
  obtain ⟨k,hk⟩ := dvd_mul_of_dvd_right (dvd_prod_of_mem id hp : p ∣ span s) l.a
  change l.a * span s = p * k at hk
  rw [hk,mul_comm p]
  exact (l.bump_periodic p).nat_mul k m

lemma coeff_periodic (χ : AddChar G ℂ) (s) :
    Function.Periodic (l.coeff χ s) (period l.a s) :=
  fun m => congrArg χ (l.vector_periodic s m)

lemma coeff_norm [Fintype G] (χ : AddChar G ℂ) (s m) : ‖l.coeff χ s m‖ = 1 := χ.norm_apply _

lemma vector_union (hd : Disjoint s t) (m) :
    l.vector (s ∪ t) m = l.vector s m + ∑ d ∈ t, l.bump d m := by
  rw [vector,vector,sum_union hd,add_assoc]

omit [Fintype ι] in
lemma per_dvd (h : s ⊆ t) : period l.a s ∣ period l.a t :=
  mul_dvd_mul_left _ (span_dvd h)

theorem prime_full {χ : AddChar G ℂ} (hp : 0 < p) (hn : p ∉ s)
    (hc : p.Coprime (period l.a s)) :
    l.full χ (insert p s) = l.full χ s * avg p (fun m => χ (l.bump p m)) := by
  have hv : l.coeff χ (insert p s) = fun m => l.coeff χ s m * χ (l.bump p m) := by
    funext m
    rw [coeff,coeff,vector,vector,sum_insert hn,add_comm (l.bump p m),← add_assoc,
      AddChar.map_add_eq_mul]
  have he : period l.a (insert p s) = p*period l.a s := by
    rw [period,span,prod_insert hn,period,span];ring
  unfold full
  rw [he,hv]
  exact independent (l.coeff_periodic _ _) (fun m => congrArg χ (l.bump_periodic p m)) hp hc

end Law

end Carries
