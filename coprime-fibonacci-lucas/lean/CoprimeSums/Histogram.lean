module

public import CoprimeSums.Readback
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv

@[expose] public section
noncomputable section
namespace CoprimeSums
open Finset

open scoped Classical
variable {ι : Type} [Fintype ι] {L m : ℕ}

abbrev Hist (ι : Type) [Fintype ι] (L : ℕ) :=
  ↥((univ : Finset (Option ι)).finsuppAntidiag L)

def hist (L : ℕ) (f : ι → ℕ) (h : ∑ i, f i ≤ L) : Hist ι L :=
  let g : Option ι → ℕ := fun i => match i with
    | none => L - ∑ i, f i
    | some j => f j
  ⟨Finsupp.equivFunOnFinite.symm g, mem_finsuppAntidiag.mpr ⟨by
    change ∑ i, (Finsupp.equivFunOnFinite (Finsupp.equivFunOnFinite.symm g)) i = L
    rw [Equiv.apply_symm_apply,Fintype.sum_option]
    exact Nat.sub_add_cancel h,subset_univ _⟩⟩

theorem recover_hist {f g : ι → ℕ} {h : ∑ i, f i ≤ L} {k : ∑ i, g i ≤ L}
    (eq : hist L f h = hist L g k) (i : ι) : f i = g i := by
  have ha := congrArg (fun x : Hist ι L => Finsupp.equivFunOnFinite x.val (some i)) eq
  simpa [hist] using ha

theorem hist_card (ι : Type) [Fintype ι] (L : ℕ) :
    Fintype.card (Hist ι L) ≤ 2^(Fintype.card ι + L) := by
  unfold Hist
  rw [Fintype.card_coe,card_finsuppAntidiag_nat_eq_choose,card_univ,Fintype.card_option,
    show Fintype.card ι + 1 + L - 1 = Fintype.card ι + L by omega]
  exact Nat.choose_le_two_pow _ _

abbrev Code (ι : Type) [Fintype ι] (L m : ℕ) :=
  Hist ι L × (ι → Fin (m+1))

def code (L m : ℕ) (f : ι → ℕ) (h : ∑ i, f i ≤ L*(m+1)) : Code ι L m :=
  (hist L (fun i => f i / (m+1)) (by
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos m)
    rw [mul_sum,mul_comm (m+1) L]
    exact (sum_le_sum (fun i _ => Nat.mul_div_le (f i) (m+1))).trans h),
   fun i => ⟨f i % (m+1), Nat.mod_lt _ (Nat.succ_pos m)⟩)

theorem recover_code {f g : ι → ℕ} {h : ∑ i, f i ≤ L*(m+1)} {k : ∑ i, g i ≤ L*(m+1)}
    (eq : code L m f h = code L m g k) (i : ι) : f i = g i := by
  unfold code at eq
  rw [Prod.mk.injEq] at eq
  have hh : f i / (m+1) = g i / (m+1) :=
    recover_hist eq.1 i
  have hk : f i % (m+1) = g i % (m+1) := congrArg Fin.val (congrFun eq.2 i)
  exact (Nat.div_add_mod (f i) (m+1)).symm.trans (by rw [hh,hk,Nat.div_add_mod])

theorem code_card (ι : Type) [Fintype ι] [DecidableEq ι] (L m p : ℕ) (h : m+1 ≤ 2^p) :
    Fintype.card (Code ι L m) ≤ 2^(L+(p+1)*Fintype.card ι) := by
  unfold Code
  rw [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]
  refine (Nat.mul_le_mul (hist_card ι L) (Nat.pow_le_pow_left h _)).trans ?_
  rw [← pow_mul,← pow_add]
  exact le_of_eq (congrArg (fun n : ℕ => (2:ℕ)^n) (by ring))

end CoprimeSums
