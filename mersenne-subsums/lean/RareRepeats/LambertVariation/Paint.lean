module

public import RareRepeats.LambertVariation.Cover

@[expose] public section
noncomputable section
namespace LambertVariation.Cube
open Finset Real Filter
open scoped Classical

open Sieve

open Congruence
open Regime
variable {f : ℕ → ℤ} {K L : ℕ} {E : Finset ℕ}

def painted (f : ℕ → ℤ) (K : ℕ) (E : Finset ℕ) (g : ℕ → ℕ) :=
  (∀ p, g p ≤ K) ∧ ∀ S ⊆ E, ∀ k, (∀ p ∈ S, g p = k) →
    (k = 0 → S.card ≤ K) ∧ (k ≠ 0 → Good f S)

theorem paint (he : primes E) (h : Cover f K E) : ∃ g, painted f K E g := by
  obtain ⟨F,hF,hc,hd⟩ := h
  let P := F.biUnion id
  have chooseS (p : ℕ) (hp : p ∈ P) : ∃ S : ↥F, p ∈ S.val := by
    obtain ⟨S,hS,hp⟩ := mem_biUnion.mp hp
    exact ⟨⟨S,hS⟩,hp⟩
  choose s hs using chooseS
  let g (p : ℕ) := if hp : p ∈ P then (F.equivFin (s p hp)).val+1 else 0
  refine ⟨g,fun p => ?_,?_⟩
  · unfold g
    split
    · exact le_trans (Fin.isLt _) hc
    omega
  intro S hS k hk
  constructor
  · rintro rfl
    refine (card_le_card (show S ⊆ E \ P from ?_)).trans hd
    intro p hp
    refine mem_sdiff.mpr ⟨hS hp,fun hu => ?_⟩
    simpa [g,hu] using hk p hp
  intro h0
  rcases S.eq_empty_or_nonempty with ha | ⟨p,hp⟩
  · exact .inl ha
  have h1 (q) (hq : q ∈ S) : q ∈ P := by
    by_contra h'
    exact h0 ((hk _ hq).symm.trans (by simp [g,h']))
  have ha := h1 p hp
  obtain ⟨hsub,hgood⟩ := hF _ (s p ha).property
  refine hgood.subset (he.subset hsub) ?_
  intro q hq
  have hb := h1 q hq
  have h2 := (hk _ hq).trans (hk _ hp).symm
  simp only [g,dite_eq_left ha,dite_eq_left hb,Nat.add_right_cancel_iff] at h2
  exact F.equivFin.injective (Fin.ext h2) ▸ hs q hb

theorem stabilize {U : Ultrafilter ℕ} {J : Finset ℕ} {g : ℕ → ℕ}
    (h : ∀ᶠ n in (U : Filter ℕ), g n ∈ J) :
    ∃ k ∈ J, ∀ᶠ n in (U : Filter ℕ), g n = k := by
  induction J using Finset.induction_on with
  | empty => obtain ⟨_,hn⟩ := h.exists; simp at hn
  | @insert i T hi ih =>
    simp only [mem_insert,Ultrafilter.eventually_or] at h
    rcases h with h|h
    · exact ⟨i,mem_insert_self _ _,h⟩
    obtain ⟨k,hk,h'⟩ := ih h
    exact ⟨k,mem_insert_of_mem hk,h'⟩

def initial (L m : ℕ) := (range m).filter (fun p => Nat.Prime p ∧ L < p)

theorem limit (h : ∀ E, primes E → (∀ p ∈ E, L < p) → Cover f K E) :
    ∃ g, ∀ E, primes E → (∀ p ∈ E, L < p) → painted f K E g := by
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hp (m) : primes (initial L m) := fun _ hu => (mem_filter.mp hu).2.1
  choose G hG using fun m => paint (hp m) (h _ (hp m) (fun _ hu => (mem_filter.mp hu).2.2))
  have h1 (p : ℕ) : ∀ᶠ n in (U : Filter ℕ), G n p ∈ range (K+1) :=
    Eventually.of_forall fun n => mem_range.mpr (Nat.lt_succ_of_le ((hG n).1 p))
  choose g hg hg' using fun p => stabilize (g:=fun n => G n p) (h1 p)
  refine ⟨g,fun E he hl => ⟨fun p => Nat.le_of_lt_succ (mem_range.mp (hg p)),?_⟩⟩
  have h2 (p : ℕ) (_ : p ∈ E) : ∀ᶠ n in (U : Filter ℕ), p < n ∧ G n p = g p :=
    ((eventually_gt_atTop p).filter_mono (Ultrafilter.of_le atTop)).and (hg' p)
  obtain ⟨n,hn⟩ := ((eventually_all_finset E).mpr h2).exists
  intro S hs k hk
  exact (hG n).2 S (fun p hu => mem_filter.mpr ⟨mem_range.mpr (hn p (hs hu)).1,
    he p (hs hu),hl p (hs hu)⟩) k fun p hu => (hn p (hs hu)).2.trans (hk p hu)

theorem partition (A : Sequence 2 f) (hf : ∀ v, f v = 0 ∨ f v = 1) :
    ∃ K L : ℕ, ∃ g : ℕ → ℕ, (∀ p, g p ≤ K) ∧
      ∀ E, primes E → (∀ p ∈ E, L < p) → ∀ k, (∀ p ∈ E, g p = k) → Good f E := by
  obtain ⟨K,L,h⟩ := covering_primes A hf
  obtain ⟨g,hg⟩ := limit h
  let D := {p | Nat.Prime p ∧ L < p ∧ g p = 0}
  have fin : D.Finite := by
    by_contra hn
    obtain ⟨S,hs,hc⟩ := Set.Infinite.exists_subset_card_eq hn (K+1)
    have hd (p) (hp : p ∈ S) : Nat.Prime p ∧ L < p ∧ g p = 0 := hs hp
    have hh := hg S (fun _ hp => (hd _ hp).1) (fun _ hp => (hd _ hp).2.1)
    have := (hh.2 S (Subset.refl S) 0 (fun _ hp => (hd _ hp).2.2)).1 rfl
    omega
  obtain ⟨M,hM⟩ := fin.bddAbove
  refine ⟨K,max L M,g,(hg ∅ (by simp [primes]) (by simp)).1,?_⟩
  intro E he hl k hk
  rcases E.eq_empty_or_nonempty with h|⟨p,hp⟩
  · exact .inl h
  have hl' := fun p hp => lt_of_le_of_lt (le_max_left _ _) (hl p hp)
  refine ((hg E he hl').2 E (Subset.refl E) k hk).2 ?_
  rintro rfl
  exact (hl p hp).not_ge (le_max_of_le_right (hM (show p ∈ D from ⟨he p hp,hl' p hp,hk p hp⟩)))

end LambertVariation.Cube
