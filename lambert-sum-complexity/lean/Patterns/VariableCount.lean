module
public import Patterns.WholeMap

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

namespace Rigidity
open E257 Signal Prism Words MvPolynomial
open scoped Classical
variable {σ ι τ : Type} {a b k s r t n d m Z : ℕ}
variable [Fintype ι]
variable {p : ι → Finset ℕ} {H : ℕ} {A : Set ℕ} {U V : Finset ℕ}

lemma path_card (hl : (labels p).card ≤ k) (hk : 1 ≤ k)
    (f : Finset ℕ → Finset ℕ) (hf : ∀ U, f U ⊆ U) (hc : ∀ i, (f (p i)).card = r)
    (hr : r ≤ t) : (univ.image (fun i => f (p i))).card ≤ k^t := by
  have hs : univ.image (fun i => f (p i)) ⊆ (labels p).powersetCard r := by
    intro V hV
    obtain ⟨i,_,rfl⟩ := mem_image.mp hV
    exact mem_powersetCard.mpr ⟨(hf _).trans (labels_sub _ _),hc _⟩
  exact (card_le_card hs).trans ((card_powersetCard _ _).trans_le
    ((Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left hl _).trans
    (Nat.pow_le_pow_right hk hr))))

theorem var_count (hk : 1 ≤ k) (hl : (labels p).card ≤ k) (e : Packet a k s p)
    (hh : ∀ i, Count (p i) H = s/2) (m n : ℕ) :
    Fintype.card (Vars p H a k m n) ≤
      (top k*((k+1)*(k+1)))*(k+2)*(m + k^((s+1)/2)*n) := by
  have h₁ : (leftSet p H).card ≤ k^((s+1)/2) :=
    path_card hl hk (low H) (low_sub H) (r:=s/2) hh (by omega)
  have h₂ : (rightSet p H).card ≤ k^((s+1)/2) := by
    refine path_card hl hk (high H) (high_sub H) (r:=s-s/2) (fun i => ?_) (by omega)
    have hc := card_union_of_disjoint (apart H (p i))
    rw [partition,e.sizes,show (low H (p i)).card = s/2 from hh i] at hc
    omega
  have h₃ := (Nat.card_divisors_le_self a).trans e.le
  simp only [Vars,Block,fields,Fintype.card_prod,Fintype.card_sum,Fintype.card_option,
    Fintype.card_coe,Fintype.card_fin]
  rw [mul_assoc _ (k+2)]
  apply Nat.mul_le_mul (Nat.mul_le_mul_right _ h₃)
  rw [mul_add (k+2),add_comm ((k+2)*m)]
  apply Nat.add_le_add
  · rw [← mul_assoc,mul_comm _ n]
    exact Nat.mul_le_mul_left _ ((Nat.add_le_add h₁ h₂).trans (by
      rw [← two_mul]; gcongr; omega))
  · rw [mul_comm]
    gcongr; omega

lemma base_bound (hk : 2 ≤ k) :
    2^k*((2^k+1)*(k+2))+1 ≤ 2^(5*k) := by
  have h : 2^k+1 ≤ 2^(k+1) := by rw [pow_succ]; have := @Nat.lt_two_pow_self k; omega
  have h' : k+2 ≤ 2^(k+1) := Nat.lt_two_pow_self
  have h₁ := Nat.mul_le_mul_left (2^k) (Nat.mul_le_mul h h')
  rw [← pow_add,← pow_add] at h₁
  exact (Nat.succ_le_of_lt (lt_of_le_of_lt h₁
    (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega : k+((k+1)+(k+1)) < 5*k))))

open Box
lemma overhead (hk : 5 ≤ k) : 5*k * (top k*((k+1)*(k+1))*(k+2)) ≤ k^100 := by
  have h := Under.one (le_refl k)
  have h1 := h.add (Under.one (by omega : 1 ≤ k)) (by omega)
  have h2 := h.add (Under.one (by omega : 2 ≤ k)) (by omega)
  exact (((Under.one hk).mul h).mul (((h1.mul h2).mul (h1.mul h1)).mul h2)).mono
    (by omega) (by decide)

end Rigidity

end Patterns
