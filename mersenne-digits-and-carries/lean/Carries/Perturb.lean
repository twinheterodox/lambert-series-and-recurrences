module
public import Carries.Product
public import Carries.Affected
public import Carries.Recurrence

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open Pool
open scoped Classical
variable {ι G : Type} [Fintype ι] [AddCommGroup G] [Fintype G]
  {s t u g : Finset ℕ} {X P i D T : ℕ} {r : ℝ}

namespace Piece
variable (h : Piece r T D i s t P u g)
include h

lemma apart : Disjoint s u := separate h.large (fun _ hd => (h.support _ hd).2)

lemma later_all : ∀ d ∈ s ∪ u, Above d g := by
  intro d hd p hp
  rcases mem_union.mp hd with e|e
  · exact ((above_sup e).trans_lt h.large).trans (h.newPrime _ hp)
  exact (above_sup e).trans_lt ((le_max_right _ _).trans_lt (h.later p hp))

lemma disjoint : Disjoint (s ∪ u) g :=
  disjoint_left.mpr fun _ h1 h2 => lt_irrefl _ (h.later_all _ h1 _ h2)

lemma old_pos (hs : Positive s) : Positive (s ∪ u) :=
  hs.union (fun _ hd => h.pos.trans_le (h.support _ hd).2)

lemma cheap : 1/(P:ℝ) ≤ q (i+1) := by
  rw [q_eq]
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h.growth)

lemma partial_cost (l : Law ι G) (χ : AddChar G ℂ) (hx : 0 < X) (ht : l.top ≤ X) :
    ‖avg X (l.coeff χ t) - avg X (l.coeff χ s)‖ ≤
      4*Fintype.card ι*(q (i+1)+2*δ i) := by
  have hp : Positive (insert P g) := by
    intro d hd
    rcases mem_insert.mp hd with rfl|h'
    · exact h.pos
    exact (h.primes _ h').pos
  have hn : P ∉ g := fun he => lt_irrefl _ (h.newPrime _ he)
  refine (l.affected hp hx ht ?_ χ).trans ?_
  · intro m hm
    rw [h.join,l.vector_union h.disjoint,l.drop_block h.apart (fun _ hd => (h.support _ hd).1) m
      (fun j => hm j _ (mem_insert_self _ _))]
    have hz (d) (hd : d ∈ g) : l.bump d m = 0 := sum_eq_zero fun j _ =>
      ite_eq_right (hm j _ (mem_insert_of_mem hd))
    rw [sum_eq_zero hz,add_zero]
  rw [mass,sum_insert hn]
  exact mul_le_mul_of_nonneg_left (add_le_add h.cheap h.high) (by positivity)

lemma full_cost (hs : Positive s) (l : Law ι G) (χ : AddChar G ℂ) :
    ‖l.full χ (s ∪ u)‖ ≤ ‖l.full χ s‖ + 4*Fintype.card ι*q (i+1) := by
  let L := period l.a (s ∪ u)
  let X := L*(l.top+1)
  have hl : 0 < L := period_pos l.pos (h.old_pos hs)
  have hx : 0 < X := Nat.mul_pos hl (Nat.succ_pos _)
  have ht : l.top ≤ X := (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ hl)
  have hd : L ∣ X := dvd_mul_right _ _
  have hp : Positive {P} := by simpa [Positive] using h.pos
  have he := l.affected (s := s) (t := s ∪ u) hp hx ht
    (fun m hm => l.drop_block h.apart (fun _ hv => (h.support _ hv).1)
      m (fun j => hm j P (mem_singleton_self _))) χ
  rw [avg_periodic (l.coeff_periodic _ _) hx hd,
    avg_periodic (l.coeff_periodic _ _) hx ((l.per_dvd subset_union_left).trans hd),
    mass,sum_singleton] at he
  apply (norm_le_norm_sub_add _ _).trans
  rw [add_comm]
  exact add_le_add le_rfl (he.trans (mul_le_mul_of_nonneg_left h.cheap (by positivity)))

end Piece

end Carries
