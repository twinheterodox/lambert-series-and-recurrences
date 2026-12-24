module

public import RareRepeats.SparseDigits
public import RareRepeats.Fractions
public import RareRepeats.SparseLambert.Rational

@[expose] public section
noncomputable section
namespace RareRepeats
open Filter Finset
open scoped Classical

/-- A thin rational subsum is finite by the sparse Lambert series criterion. -/
theorem thinOdd (a : ℕ → Bool) (h : Thin a) (hr : Rational (subsum a)) :
    OddDen (subsum a) := by
  let c : ℕ → ℤ := fun i => if a i then 1 else 0
  have hm : Summable (SparseLambert.mass c) := by
    apply h.congr
    intro i
    cases ha : a i <;> simp [SparseLambert.mass,c,ha]
  have he : SparseLambert.value 2 c = subsum a := by
    apply tsum_congr
    intro i
    cases ha : a i <;> simp [c,ha,digit,w]
  have hrat := hr.not_irrational
  unfold Irrational at hrat
  obtain ⟨q,hq⟩ := not_not.mp hrat
  have hf := (SparseLambert.rational_iff 2 c (by decide) hm).mp ⟨q,he.trans hq.symm⟩
  obtain ⟨N,hN⟩ := hf.bddAbove
  have hs : subsum a = partialSum a N := by
    apply tsum_eq_sum
    intro n hn
    have hz : c n = 0 := by
      by_contra hnz
      exact hn (mem_range.mpr (Nat.lt_succ_of_le (hN (show n ∈ {i | c i ≠ 0} from hnz))))
    cases ha : a n <;> simp [c,ha,digit] at hz ⊢
  exact hs.symm ▸ odd_prefix a N

def DyadicEstimate :=
  ∀ a : ℕ → Bool, Thin a → Irrational (subsum a) → ∀ᶠ i : ℕ in atTop,
    ∀ p : ℤ, q (2*i) < |subsum a - (p:ℝ)*q i|

theorem obstruction (hd : DyadicEstimate) : ThinObstruction :=
  fun a ha => ⟨thinOdd a ha,hd a ha⟩

end RareRepeats
