module

public import CoprimeSums.Histogram

@[expose] public section
noncomputable section
namespace CoprimeSums
open Finset

namespace World
open scoped Classical

variable {w : World} {q r R : ℕ} {ι F : Type} [Fintype ι]
    {color : ℕ → ι} {a : ι} {x y : ℕ → ℕ}

abbrev Locations (w : World) (ι : Type) := ↥(Icc 1 w.H) × ι
abbrev Stored (w : World) (ι : Type) [Fintype ι] := Code (w.Locations ι) (2310*w.H) w.m

def counts (w : World) (color : ℕ → ι) (N : ℕ) (i : w.Locations ι) :=
  w.record color N i.1.val i.2

theorem Draw.space {N : ℕ} (h : w.Draw N) (color : ℕ → ι) :
    ∑ i, w.counts color N i ≤ 2310*w.H*(w.m+1) := by
  rw [Fintype.sum_prod_type]
  change ∑ j : ↥(Icc 1 w.H), (fun i => ∑ u, w.record color N i u) j.val ≤ _
  rw [sum_coe_sort _ (fun i => ∑ u, w.record color N i u)]
  exact record_sum h color

def Draw.store {N : ℕ} (h : w.Draw N) (color : ℕ → ι) : w.Stored ι :=
  code _ _ _ (h.space color)

theorem load_store {N M : ℕ} {u : w.Draw N} {v : w.Draw M}
    (he : u.store color = v.store color) :
    ∀ j ∈ Icc 1 w.H, ∀ i, w.record color N j i = w.record color M j i := by
  intro j hj i
  unfold Draw.store at he
  exact recover_code he (⟨j,hj⟩,i)

theorem stored_card (w : World) (ι : Type) [Fintype ι] (p : ℕ) (hp : w.m+1 ≤ 2^p) :
    Fintype.card (w.Stored ι) ≤ 2^(2310*w.H+(p+1)*(w.H*Fintype.card ι)) := by
  refine (code_card (w.Locations ι) (2310*w.H) w.m p hp).trans ?_
  simp [Locations]

abbrev Messages (w : World) (q R : ℕ) :=
  (d : ↥(w.rows q)) → Fin (w.capacity q R d.val)

def bits (w : World) (q R : ℕ) := ∑ d ∈ w.rows q, w.H / (margin q * R * d)

theorem message_card (w : World) (q R : ℕ) :
    Fintype.card (w.Messages q R) = 2^(w.bits q R) := by
  unfold Messages bits
  rw [Fintype.card_pi]
  simp only [Fintype.card_fin]
  unfold capacity
  rw [prod_pow_eq_pow_sum, sum_coe_sort _ (fun d => w.H / (margin q * R * d))]

def extend (z : w.Messages q R) (d : ℕ) :=
  if h : d ∈ w.rows q then (z ⟨d,h⟩).val else 0

theorem extend_bounded (z : w.Messages q R) (d : ℕ) (hd : d ∈ w.rows q) :
    extend z d < w.capacity q R d := by
  rw [extend,dite_eq_left hd]
  exact (z ⟨d,hd⟩).isLt

def small (w : World) (q R : ℕ) (S : Set F) (T : ℕ → F) :=
  ∀ N tag, w.Scheduled tag N → w.spaced (avoidFactor q) (margin q) R tag →
    ∀ d ∈ w.rows q, T (N/d) ∈ S ∧ T (N/d+w.H/d) ∈ S

end World
end CoprimeSums
