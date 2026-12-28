module
public import Carries.Definitions
public import Carries.FixedTable

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory
open scoped Classical ENNReal

lemma distinguish {K L : Set Cut} (hk : IsCompact K) (hl : IsCompact L)
    (h : ∀ u ∈ K, ∀ v ∈ L, (∀ d, Hits d u ↔ Hits d v) → False) :
    ∃ (D : ℕ) (A : Set Cut), 0 < D ∧ K ⊆ A ∧ Disjoint A L ∧ Val D (· ∈ A) := by
  let b := fun d u => decide (Hits d u)
  let U (n : ℕ) := {x : Cut × Cut | b (n+1) x.1 ≠ b (n+1) x.2}
  have ho (n) : IsOpen (U n) := by
    have hc : Cyl (n+1) (b (n+1)) := by
      intro u v he; simp only [b,hits_cyl _ he]
    have ht := hc.cont (Nat.succ_pos _)
    exact (isClosed_eq (ht.comp continuous_fst) (ht.comp continuous_snd)).isOpen_compl
  have hu : K ×ˢ L ⊆ ⋃ n, U n := by
    intro x hx
    by_contra hn
    apply h x.1 hx.1 x.2 hx.2
    rintro (_|n)
    · simp [Hits]
    have he : b (n+1) x.1 = b (n+1) x.2 :=
      not_ne_iff.mp fun h => hn (Set.mem_iUnion.mpr ⟨n,h⟩)
    exact ⟨fun a => of_decide_eq_true (he.symm.trans (decide_eq_true a)),
      fun a => of_decide_eq_true (he.trans (decide_eq_true a))⟩
  obtain ⟨s,hs⟩ := (hk.prod hl).elim_finite_subcover U ho hu
  let D := ∏ n ∈ s, (n+1)
  let A := {u | ∃ v ∈ K, ∀ n ∈ s, b (n+1) v = b (n+1) u}
  refine ⟨D,A,prod_pos (fun _ _ => Nat.succ_pos _),fun u hu => ⟨u,hu,fun _ _ => rfl⟩,
    Set.disjoint_left.mpr ?_,?_⟩
  · rintro u ⟨v,hv,he⟩ hu
    obtain ⟨n,hn,hg⟩ := Set.mem_iUnion₂.mp (hs (show (v,u) ∈ K ×ˢ L from ⟨hv,hu⟩))
    exact hg (he n hn)
  intro u v he
  have he' (n) (hn : n ∈ s) : b (n+1) u = b (n+1) v := by
    simp only [b,he _ (dvd_prod_of_mem (fun i => i+1) hn)]
  exact propext ⟨fun ⟨x,hx,hh⟩ => ⟨x,hx,fun n hn => (hh n hn).trans (he' n hn)⟩,
    fun ⟨x,hx,hh⟩ => ⟨x,hx,fun n hn => (hh n hn).trans (he' n hn).symm⟩⟩

end Carries
