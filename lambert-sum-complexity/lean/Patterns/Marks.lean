module
public import Patterns.Origin

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

namespace Signal
open E257 Sieve Pool Real
open scoped Classical
variable {A : Set ℕ} {a b n t D Z k P H L K : ℕ}
open CRT

variable {ι : Type} [Fintype ι]

def tall (f : ι → ℕ → ℤ) (H : ℕ) :=
  (univ : Finset ι).sup fun i => (Icc 1 H).sup fun j => (f i j).natAbs

lemma below (f : ι → ℕ → ℤ) (i : ι) (hj : 1 ≤ n) (hj' : n ≤ H) :
    (f i n).natAbs ≤ tall f H :=
  (le_sup (f:=fun j => (f i j).natAbs) (mem_Icc.mpr ⟨hj,hj'⟩)).trans
    (le_sup (f:=fun i => (Icc 1 H).sup fun j => (f i j).natAbs) (mem_univ i))

lemma Legal.reduce {Z' : ℕ} (h : Legal Z t D) (hz : Z' ≤ Z) : Legal Z' t D :=
  ⟨h.1,h.2.1,fun p hp hd => hz.trans_lt (h.2.2 p hp hd)⟩

lemma Legal.cop (h : Legal Z t D) (hn : 0 < n) (hle : n ≤ Z) : n.Coprime D :=
  Nat.coprime_of_dvd fun p hp hpn hd =>
    (h.2.2 p hp hd).not_ge ((Nat.le_of_dvd hn hpn).trans hle)

structure Marks (A : Set ℕ) (a t Z : ℕ) (σ : ι → Bool) (d : ι → ℕ) : Prop where
  legal : ∀ i, Legal Z t (d i)
  separate : Pair d
  off : ∀ i, σ i = false → d i = 1
  on : ∀ i, σ i = true → height A a t ≤ count A (a*d i)

theorem mark (A : Set ℕ) (a t Z : ℕ) (σ : ι → Bool) :
    ∃ d, Marks A a t Z σ d := by
  suffices ∀ U : Finset ι, ∃ d : ι → ℕ, (∀ i, Legal Z t (d i)) ∧ Pair d ∧
      (∀ i, i ∉ U → d i = 1) ∧ (∀ i ∈ U, height A a t ≤ count A (a*d i)) by
    obtain ⟨d,hl,hp,ho,hi⟩ := this (univ.filter fun i => σ i = true)
    exact ⟨d,hl,hp,fun i h => ho i (by simp [h]),fun i h => hi i (by simp [h])⟩
  intro U
  induction U using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => 1,fun _ => ⟨one_pos,by simp,fun p hp hd => (hp.not_dvd_one hd).elim⟩,
      fun _ _ _ => Nat.coprime_one_left _,fun _ _ => rfl,by simp⟩
  | @insert i U h ih =>
    obtain ⟨d,h₁,h₂,h₃,h₄⟩ := ih
    obtain ⟨e,he,hc⟩ := attained A a t (Z+univ.sup d)
    have hc' (j) : Nat.Coprime (d j) e :=
      he.cop (h₁ j).1 ((le_sup (f:=d) (mem_univ j)).trans (Nat.le_add_left _ _))
    refine ⟨Function.update d i e,?_,?_,?_,?_⟩
    · intro j
      by_cases hj : j = i
      · subst j; rw [Function.update_self]; exact he.reduce (Nat.le_add_right _ _)
      rw [Function.update_of_ne hj]
      exact h₁ _
    · intro j l hne
      by_cases hj : j = i
      · subst j; rw [Function.update_self,Function.update_of_ne hne.symm]; exact (hc' _).symm
      rw [Function.update_of_ne hj]
      by_cases hl : l = i
      · subst l; rw [Function.update_self]; exact hc' _
      rw [Function.update_of_ne hl]
      exact h₂ _ _ hne
    · intro j hj
      simp only [mem_insert,not_or] at hj
      rw [Function.update_of_ne hj.1,h₃ _ hj.2]
    · intro j hj
      rcases mem_insert.mp hj with rfl|hj
      · rw [Function.update_self]; exact hc
      rw [Function.update_of_ne (show j ≠ i by rintro rfl; contradiction)]
      exact h₄ _ hj

end Signal

end Patterns
