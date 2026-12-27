module
public import Subsum.Load

@[expose] public section

noncomputable section
namespace Subsum
open Finset

open scoped Classical
variable {D m L N J n y V H G h : ℕ} {S : Finset ℕ} {C : ℝ}

structure Usable (D m L N J n y : ℕ) : Prop where
  low : n < y
  high : y+L ≤ 2*n
  safe : ¬ hitsSome m L N (hazard D m L N) y
  size : #(sites m L N y) ≤ J

structure Pack (D m L N J n H : ℕ) (S : Finset ℕ) : Prop where
  card : #S = H
  good : ∀ y ∈ S, Usable D m L N J n y
  apart : (S : Set ℕ).PairwiseDisjoint (readSet D m L N)

def Enough (D m L N J H : ℕ) := ∀ n, m < n → 2*n ≤ N → ∃ S, Pack D m L N J n H S

theorem choose_one {P : ℕ → Prop} (hp : Thin P C) (hc : C ≤ 1/4)
    (hn : 2*L < n) : ∃ y, n < y ∧ y+L ≤ 2*n ∧ ¬ P y := by
  by_contra! hh
  have he : Ioc n (2*n-L) ⊆ (Icc 1 (2*n)).filter P := by
    intro y hy
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hy
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,hh y hl (by omega)⟩
  have ht := (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card he)).trans
    ((hp.card _).trans (mul_le_mul_of_nonneg_right hc (by positivity)))
  rw [Nat.card_Ioc,Nat.cast_sub (by omega),Nat.cast_sub (by omega)] at ht
  push_cast at ht
  have hs : 2*(L:ℝ) < n := by exact_mod_cast hn
  linarith

def pricePack (D m L h G J H : ℕ) (C : ℝ) :=
  C*(edgeLoss D m L + cutLoss D G L h C) + C/J + ((H:ℝ)*J*L)*(L*(C*(2/m:ℝ)))

theorem packing (hlp : 0 < L) (hm : 0 < m) (hg : 2 ≤ G) (hs : 2*(G*L+L) ≤ m) (hd : m < D)
    (hn : N ≤ 2^h) (hj : 0 < J) (hc : Control (rel m L N) C)
    (hcost : pricePack D m L h G J H C ≤ 1/4) :
    Enough D m L N J H := by
  intro n hn' hn''
  have h₁ := transfer hc ((border_mass hd (by omega : L ≤ m)).either
    (overlap_mass hg hs hd hn hc))
  have h₂ := h₁.either (oversized hc hj)
  have main (k : ℕ) (hk : k ≤ H) : ∃ S, Pack D m L N J n k S := by
    induction k with
    | zero => exact ⟨∅,by simp,by simp,by simp⟩
    | succ k ih =>
      obtain ⟨S,hS⟩ := ih (by omega)
      let A := S.biUnion (readSet D m L N)
      have hA : #A ≤ H*J*L := by
        refine card_biUnion_le.trans (le_trans (b:=∑ _ ∈ S, J*L)
          (sum_le_sum fun y hy => (read_card ..).trans
            (Nat.mul_le_mul_right _ (hS.good y hy).size)) ?_)
        simp only [sum_const,smul_eq_mul,hS.card,← mul_assoc]
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))
      have ht := h₂.either (avoided hm hd.le hc A)
      have hb := hc.pos
      obtain ⟨y,hl,hu,hy⟩ := choose_one ht (le_trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_right (show (#A:ℝ) ≤ (H:ℝ)*J*L by exact_mod_cast hA)
          (by positivity))) hcost) (by omega : 2*L < n)
      simp only [not_or,not_lt,not_not] at hy
      have sep (z) (hz : z ∈ S) : Disjoint (readSet D m L N z) (readSet D m L N y) :=
        Disjoint.mono_left (subset_biUnion_of_mem _ hz) hy.2
      have hny : y ∉ S := by
        intro h
        have hr : y%D ∈ readSet D m L N y :=
          mem_biUnion.mpr ⟨y,site_mem (by omega) (by omega) (.root ..),
            mem_Ico.mpr ⟨le_rfl,by omega⟩⟩
        exact disjoint_left.mp (sep y h) hr hr
      refine ⟨insert y S,by rw [card_insert_of_notMem hny,hS.card],?_,?_⟩
      · intro z hz
        rcases mem_insert.mp hz with rfl|hz
        · exact ⟨hl,hu,hy.1.1,hy.1.2⟩
        · exact hS.good z hz
      · intro z hz t ht hzt
        rcases mem_insert.mp hz with rfl|hzs <;> rcases mem_insert.mp ht with rfl|hts
        · exact (hzt rfl).elim
        · exact (sep t hts).symm
        · exact sep z hzs
        · exact hS.apart hzs hts hzt
  exact main H le_rfl

end Subsum
