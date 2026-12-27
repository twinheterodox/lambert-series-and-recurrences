module
public import Patterns.Representation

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

def indices (D r : ℕ) := D.divisors.filter (fun d => Ω d = r)

def divisorMatrix (A : Set ℕ) (a D E r t : ℕ) :
    Matrix (↥(indices D r)) (↥(indices E t)) ℂ :=
  Matrix.of fun d e => if a*d.val*e.val ∈ A then 1 else 0

def takeProduct (hu : primes Z U) (r : ℕ) : Slice U r ↪ ↥(indices (bulk U) r) where
  toFun x := ⟨bulk x.val,by
    obtain ⟨hs,hx⟩ := mem_powersetCard.mp x.property
    have h := Layer.avail.sub hu hs
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨prod_dvd_prod_of_subset _ _ _ hs,(Layer.avail.prod_pos hu).ne'⟩,
        (omega_sf h.sqfree).trans ((congrArg Finset.card h.factors).trans hx)⟩⟩
  inj' := by
    intro x y he
    have hx := Layer.avail.sub hu (mem_powersetCard.mp x.property).1
    have hy := Layer.avail.sub hu (mem_powersetCard.mp y.property).1
    have h : bulk x.val = bulk y.val := congrArg Subtype.val he
    exact Subtype.ext (hx.factors.symm.trans ((congrArg Nat.primeFactors h).trans hy.factors))

theorem transfer (hu : primes Z U) (hv : primes Z V)
    (h : Resistant (table A a U V r t) m n) :
    Resistant (divisorMatrix A a (bulk U) (bulk V) r t) m n := by
  intro M hm
  let f := takeProduct hu r
  let g := takeProduct hv t
  refine lt_of_lt_of_le (h (M.submatrix f g) ?_) (M.rank_submatrix_le _ _)
  refine le_trans (card_le_card_of_injOn (Prod.map f g) ?_ ?_) hm
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
  · intro x _ y _ he
    exact Prod.ext (f.injective (congrArg Prod.fst he)) (g.injective (congrArg Prod.snd he))

def Example (A : Set ℕ) (Z k a r t m n : ℕ) :=
  ∃ D E : ℕ, Squarefree D ∧ Squarefree E ∧ D.Coprime E ∧
    (∀ q ∈ D.primeFactors, Z < q) ∧ (∀ q ∈ E.primeFactors, Z < q) ∧
    Ω (a*D*E) ≤ k ∧ Resistant (divisorMatrix A a D E r t) m n

theorem make_example (ha : 0 < a) (hp : primes Z (U ∪ V)) (hd : Disjoint U V)
    (hk : (U ∪ V).card + Ω a ≤ k) (h : Resistant (table A a U V r t) m n) :
    Example A Z k a r t m n := by
  have hu := Layer.avail.sub hp (show U ⊆ U ∪ V from subset_union_left)
  have hv := Layer.avail.sub hp (show V ⊆ U ∪ V from subset_union_right)
  refine ⟨bulk U,bulk V,hu.sqfree,hv.sqfree,?_,?_,?_,?_,transfer hu hv h⟩
  · rw [bulk,bulk,← Nat.disjoint_primeFactors hu.prod_pos.ne' hv.prod_pos.ne',
      hu.factors,hv.factors]
    exact hd
  · rw [bulk,hu.factors]
    exact fun q hq => Nat.cast_lt.mp (hu q hq).2.1
  · rw [bulk,hv.factors]
    exact fun q hq => Nat.cast_lt.mp (hv q hq).2.1
  · rw [mul_assoc,bulk,bulk,← prod_union hd,Ω_mul ha (Layer.avail.prod_pos hp),
      omega_sf (Layer.avail.sqfree hp),Layer.avail.factors hp,add_comm]
    exact hk

end Rigidity

end Patterns
