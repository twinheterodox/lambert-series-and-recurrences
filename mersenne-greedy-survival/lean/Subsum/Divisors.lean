module
public import Subsum.Translate

@[expose] public section

noncomputable section
namespace Subsum
open Finset

variable {m h N L J q p : ℕ}

def roots (m L N J : ℕ) := (range (N+1)).filter (fun y => #(sites m L N y) ≤ J)
def tones (m L N y : ℕ) := box (coords m L N y) (band m)
def danger (m L N J : ℕ) :=
  (roots m L N J).biUnion fun y => (tones m L N y).biUnion fun a =>
    (tones m L N y).biUnion fun b => (a-b).primeFactors

theorem force_clean (hp : p.Prime) (hd : p ∣ q) (hn : p ∉ danger m L N J) :
    Clean m L N J q := by
  intro y hy hs a ha b hb he
  have hr : y ∈ roots m L N J := mem_filter.mpr ⟨mem_range.mpr (by omega),hs⟩
  have aux (a b : ℕ) (ha : a ∈ tones m L N y) (hb : b ∈ tones m L N y)
      (h : b ≡ a [MOD q]) (hl : b < a) : False := by
    have hq := (Nat.modEq_iff_dvd' hl.le).mp h
    apply hn
    exact mem_biUnion.mpr ⟨y,hr,mem_biUnion.mpr ⟨a,ha,mem_biUnion.mpr ⟨b,hb,
      hp.mem_primeFactors (hd.trans hq) (by omega)⟩⟩⟩
  exact le_antisymm (le_of_not_gt (aux _ _ hb ha he.symm)) (le_of_not_gt (aux _ _ ha hb he))

theorem union_cap {α : Type*} (S : Finset α) (f : α → Finset ℕ) (k : ℕ)
    (hf : ∀ i ∈ S, #(f i) ≤ k) : #(S.biUnion f) ≤ #S*k := by
  refine card_biUnion_le.trans ?_
  simpa using (sum_le_sum hf)

theorem tone_cap {y a b : ℕ} (hm : m ≤ N) (hj : J+1 ≤ m)
    (hy : y ∈ roots m L N J) (ha : a ∈ tones m L N y) :
    #(a-b).primeFactors ≤ 8*N+2 := by
  by_cases hz : a-b = 0
  · simp [hz]
  have hs : #(coords m L N y) ≤ m :=
    (card_insert_le _ _).trans ((Nat.succ_le_succ (mem_filter.mp hy).2).trans hj)
  have hn (i : ℕ) (hi : i ∈ coords m L N y) : i ≤ N := by
    rcases mem_insert.mp hi with rfl|h
    · omega
    · exact (at_site h).2
  have hx : a-b ≤ 2^(8*N) := by
    refine (Nat.sub_le a b).trans ((box_max hn ha).trans ?_)
    have hc : #(coords m L N y) ≤ 2^N := (hs.trans hm).trans (Nat.lt_two_pow_self).le
    refine (Nat.mul_le_mul_right _ hc).trans ?_
    rw [band,← pow_add,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have := many_factors (by omega : 0 < a-b) hx 1
  omega

theorem danger_size (hm : m ≤ N) (hj : J+1 ≤ m) (hn : N ≤ 2^h) :
    #(danger m L N J) ≤ 2^((h+1)+(6*m*(J+1)+(6*m*(J+1)+(h+4)))) := by
  let t := 2^(6*m*(J+1))
  have hc (y) (hy : y ∈ roots m L N J) : #(tones m L N y) ≤ t := by
    refine (box_card _ _).trans ?_
    unfold band t
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _
      ((card_insert_le _ _).trans (Nat.succ_le_succ (mem_filter.mp hy).2)))
  have he : #(roots m L N J) ≤ 2^(h+1) := by
    refine (card_filter_le _ _).trans ?_
    rw [card_range,pow_succ]
    have : 0 < 2^h := by positivity
    omega
  rw [pow_add _ (h+1),pow_add _ (6*m*(J+1)),pow_add _ (6*m*(J+1))]
  refine le_trans (union_cap _ _ _ ?_) (Nat.mul_le_mul_right _ he)
  intro y hy
  refine le_trans (union_cap _ _ _ ?_) (Nat.mul_le_mul_right _ (hc y hy))
  intro a ha
  refine le_trans (union_cap _ _ _ ?_) (Nat.mul_le_mul_right _ (hc y hy))
  intro b _
  refine (tone_cap hm hj hy ha).trans ?_
  rw [pow_add]
  have : 0 < 2^h := by positivity
  omega

end Subsum
