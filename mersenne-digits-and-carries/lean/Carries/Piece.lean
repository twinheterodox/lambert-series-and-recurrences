module
public import Carries.Insert

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open Pool
open scoped Classical
variable {s t u g : Finset ℕ} {i T P D : ℕ} {r : ℝ}

def δ (i : ℕ) := (1:ℝ)/(i+1)
theorem δ_pos (i) : 0 < δ i := by unfold δ; positivity
theorem δ_zero : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat

def period (T : ℕ) (s : Finset ℕ) := T * span s
theorem period_pos (ht : 0 < T) (hs : Positive s) : 0 < period T s :=
  mul_pos ht hs.span_pos

theorem period_rot (hr : Rot r T) (hs : Positive s) :
    Rot (value s-r) (period T s) :=
  (hs.rot (dvd_mul_left _ _)).sub (hr.mul (dvd_mul_right _ _))

lemma above_sup {d : ℕ} (h : d ∈ s) : d ≤ s.sup id := le_sup (f := id) h

lemma separate {n : ℕ} (ha : s.sup id < n) (hb : ∀ d ∈ t, n ≤ d) :
    Disjoint s t := disjoint_left.mpr fun _ h1 h2 =>
      ((above_sup h1).trans_lt ha).not_ge (hb _ h2)

lemma Positive.union (hs : Positive s) (ht : Positive t) : Positive (s ∪ t) :=
  fun _ h => (mem_union.mp h).elim (hs _) (ht _)

theorem mass_nonempty (hg : 0 < mass g) : g.Nonempty := by
  apply nonempty_iff_ne_empty.mpr
  rintro rfl
  simp [mass] at hg

structure Piece (r : ℝ) (T D i : ℕ) (s t : Finset ℕ) (P : ℕ) (u g : Finset ℕ) : Prop where
  large : s.sup id < P
  preset : D < P
  growth : 2^(i+1) ≤ P
  scale : (i+1)*period T s ≤ P
  close : Accurate s i P
  support : ∀ d ∈ u, P ∣ d ∧ P ≤ d
  primes : primeSet g
  later : Above (max P (u.sup id)) g
  low : δ i ≤ mass g
  high : mass g ≤ 2*δ i
  join : t = s ∪ u ∪ g
  short : ∀ X, 0 < X → P ≤ 2*X → mean X (err (value t) r) ≤
    mean X (err (value s) r) + 30*δ i + 2*residue X
  long : mean (period T t) (err (value t) r) ≤ 30*δ i

namespace Piece
variable (h : Piece r T D i s t P u g)
include h

theorem pos : 0 < P := (Nat.zero_le _).trans_lt h.preset
theorem addPrime : g.Nonempty := mass_nonempty ((δ_pos i).trans_le h.low)
theorem newPrime (p) (hp : p ∈ g) : P < p :=
  (le_max_left _ _).trans_lt (h.later _ hp)

theorem step : Step s t P := by
  obtain ⟨p,hp⟩ := h.addPrime
  have hj := h.join
  rw [hj]
  refine ⟨h.pos,subset_union_left.trans subset_union_left,
    ⟨p,mem_union_right _ hp,fun e => ?_⟩,?_⟩
  · exact ((above_sup e).trans_lt h.large).not_ge (h.newPrime p hp).le
  intro d hd hn
  rcases mem_union.mp hd with hu|hg
  · exact (h.support d ((mem_union.mp hu).resolve_left hn)).2
  exact (h.newPrime d hg).le

theorem positive (hs : Positive s) : Positive t := by
  intro d hd
  by_cases h' : d ∈ s
  · exact hs d h'
  exact h.pos.trans_le (h.step.gap _ hd h')

theorem grows : P < t.sup id := by
  obtain ⟨p,hp⟩ := h.addPrime
  exact (h.newPrime p hp).trans_le (above_sup (by rw [h.join]; exact mem_union_right _ hp))

end Piece

theorem big_period (ht : 0 < T) (hs : Positive s) (D i : ℕ) :
    ∃ P, period T s ∣ P ∧ s.sup id < P ∧ D < P ∧ 2^(i+1) ≤ P ∧
      (i+1)*period T s ≤ P ∧ Accurate s i P := by
  obtain ⟨n,hn⟩ := eventually_atTop.mp (accurate s i)
  let k := n+s.sup id+D+2^(i+1)+i+1
  have he : k ≤ k*period T s := Nat.le_mul_of_pos_right _ (period_pos ht hs)
  have hz := Nat.zero_le (2^i)
  refine ⟨k*period T s,dvd_mul_left _ _,?_,?_,?_,?_,hn _ ?_⟩
  · unfold k at *; omega
  · unfold k at *; omega
  · unfold k at *; omega
  · exact Nat.mul_le_mul_right _ (by unfold k; omega)
  unfold k at *; omega

end Carries
