module

public import RareRepeats.LambertVariation.Discovery

@[expose] public section
noncomputable section
namespace LambertVariation
open Finset Real Filter Sieve
open scoped Classical

/-- The same argument works for unrestricted products and for a range that
moves with the ambient interval. A larger k imposes a tighter upper limit. -/
structure Regime where
  U : Ultrafilter ℕ
  low : ℕ → ℝ
  room : ℕ → ℕ → ℝ → Prop
  down : ∀ {i j k x}, j ≤ k → room i k x → room i j x
  add : ∀ {i k x y}, room i (2*k) x → room i (2*k) y → room i k (x+y)
  scale : ∀ (k M : ℕ) (_ : 1 ≤ M) (d : ℝ), ∀ᶠ i in (U : Filter ℕ),
    ∃ t : ℝ, d ≤ t ∧ low i ≤ t/(M:ℝ)^2 ∧ ∀ x ≤ 100000*t, room i k x

namespace Regime

variable (R : Regime) {P Q : ℕ → Prop}

abbrev along := (R.U : Filter ℕ)

def ready (i k : ℕ) (E : Finset ℕ) (v : ℕ) :=
  Suitable E (R.low i) v ∧ R.room i k (log v)

def Rich (P : ℕ → Prop) :=
  ∀ k D : ℕ, ∀ᶠ i in R.along, ∀ E : Finset ℕ, E.card ≤ D →
    ∃ v, R.ready i k E v ∧ P v

variable {R}

theorem Rich.exists (h : R.Rich P) : ∃ v, 1 < v ∧ P v := by
  obtain ⟨_,hi⟩ := (h 1 0).exists
  obtain ⟨v,hv,hp⟩ := hi ∅ (by simp)
  exact ⟨v,hv.1.1,hp⟩

theorem Rich.mono (h : R.Rich P) (hq : ∀ v, 1 < v → P v → Q v) : R.Rich Q := by
  intro k D
  filter_upwards [h k D] with i hi E hE
  obtain ⟨v,hv,hp⟩ := hi E hE
  exact ⟨v,hv,hq v hv.1.1 hp⟩

theorem scarce (h : ¬R.Rich P) :
    ∃ k D : ℕ, ∀ᶠ i in R.along, ∃ E : Finset ℕ, E.card ≤ D ∧
      ∀ v, R.ready i k E v → ¬P v := by
  unfold Rich at h
  push Not at h
  obtain ⟨k,D,h⟩ := h
  exact ⟨k,D,h⟩

theorem Rich.either (h : R.Rich (fun v => P v ∨ Q v)) : R.Rich P ∨ R.Rich Q := by
  by_contra! he
  obtain ⟨k,D,hk⟩ := scarce he.1
  obtain ⟨l,B,hl⟩ := scarce he.2
  obtain ⟨i,⟨E,hE,hp⟩,⟨F,hF,hq⟩,hi⟩ :=
    (hk.and (hl.and (h (max k l) (D+B)))).exists
  obtain ⟨v,⟨⟨hv,hd,ha⟩,hr⟩,hh⟩ := hi (E ∪ F)
    ((card_union_le _ _).trans (Nat.add_le_add hE hF))
  exact hh.elim (hp v ⟨⟨hv,hd.mono_right subset_union_left,ha⟩,R.down (le_max_left _ _) hr⟩)
    (hq v ⟨⟨hv,hd.mono_right subset_union_right,ha⟩,R.down (le_max_right _ _) hr⟩)

theorem Rich.finite {S : Finset ℕ} {p : ℕ → ℕ → Prop}
    (h : R.Rich (fun v => ∃ a ∈ S, p a v)) : ∃ a ∈ S, R.Rich (p a) := by
  induction S using Finset.induction_on with
  | empty => obtain ⟨_,_,a,ha,_⟩ := h.exists; simp at ha
  | @insert a S ha ih =>
    have h' : R.Rich (fun v => p a v ∨ ∃ x ∈ S, p x v) := by simpa using h
    rcases h'.either with h1|h1
    · exact ⟨a,mem_insert_self _ _,h1⟩
    · obtain ⟨x,hx,h2⟩ := ih h1
      exact ⟨x,mem_insert_of_mem hx,h2⟩

end Regime
end LambertVariation
