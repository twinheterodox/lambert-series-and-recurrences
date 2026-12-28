module
public import Carries.Choose

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open Pool
open scoped Classical
variable {s : Finset ℕ} {T D : ℕ} {r : ℝ}

structure Series (r : ℝ) (T D : ℕ) where
  S : ℕ → Finset ℕ
  P : ℕ → ℕ
  U : ℕ → Finset ℕ
  G : ℕ → Finset ℕ
  target_pos : 0 < T
  rotates : Rot r T
  positive : ∀ i, Positive (S i)
  data : ∀ i, Piece r T D i (S i) (S (i+1)) (P i) (U i) (G i)

theorem series_exists (ht : 0 < T) (hr : Rot r T) (D : ℕ) (hs : Positive s) :
    ∃ a : Series r T D, a.S 0 = s := by
  let F := {s : Finset ℕ // Positive s}
  have hn (i : ℕ) (b : F) :
      ∃ c : F, ∃ P u g, Piece r T D i b.val c.val P u g := by
    obtain ⟨c,P,u,g,h⟩ := select_piece ht hr b.property D i
    exact ⟨⟨c,h.positive b.property⟩,P,u,g,h⟩
  choose next hnext using hn
  let S : ℕ → F := Nat.rec ⟨s,hs⟩ next
  have he (i) : ∃ P u g, Piece r T D i (S i).val (S (i+1)).val P u g := hnext i (S i)
  choose P U G h using he
  exact ⟨⟨fun i => (S i).val,P,U,G,ht,hr,fun i => (S i).property,h⟩,rfl⟩

namespace Series
variable (a : Series r T D)

theorem strict : StrictMono a.P :=
  strictMono_nat_of_lt_succ (fun i => ((a.data i).grows.trans (a.data (i+1)).large))

theorem tower : Tower a.S a.P :=
  ⟨a.strict.monotone,fun i => (a.data i).step,fun i => (a.data i).close⟩

theorem initial {d : ℕ} (hd : d ≤ D) : d ∈ unionOf a.S ↔ d ∈ a.S 0 :=
  ⟨fun h => a.tower.lock 0 (hd.trans_lt (a.data 0).preset) h,fun h => in_union a.S 0 h⟩

theorem positive_union {d : ℕ} (hd : d ∈ unionOf a.S) : 0 < d := by
  obtain ⟨i,hi⟩ := Set.mem_iUnion.mp hd
  exact a.positive i d hi

theorem between :
    ∃ k : ℕ → ℕ, Tendsto k atTop atTop ∧
    ∀ᶠ X in atTop, a.P (k X) ≤ 2*X ∧ 2*X < a.P (k X+1) := by
  have he (X : ℕ) : ∃ i, 2*X < a.P i :=
    (a.strict.tendsto_atTop.eventually (eventually_gt_atTop (2*X))).exists
  let k (X : ℕ) := Nat.find (he X) - 1
  have hu (X) : 2*X < a.P (k X+1) :=
    (Nat.find_spec (he X)).trans_le (a.strict.monotone (by unfold k; omega))
  refine ⟨k,tendsto_atTop.2 (fun n => ?_),?_⟩
  · filter_upwards [eventually_ge_atTop (a.P n)] with X hX
    have h := hu X
    by_contra! hlt
    have := a.strict.monotone (show k X+1 ≤ n by omega)
    omega
  filter_upwards [eventually_ge_atTop (a.P 0)] with X hX
  have hn : 0 < Nat.find (he X) := by
    have hh := Nat.find_spec (he X)
    by_contra! h
    rw [show Nat.find (he X) = 0 by omega] at hh
    omega
  exact ⟨le_of_not_gt (Nat.find_min (he X) (show k X < Nat.find (he X) by
    unfold k; omega)),hu X⟩

theorem period_pos (i : ℕ) : 0 < period T (a.S i) :=
  Carries.period_pos a.target_pos (a.positive i)

theorem relative {i X : ℕ} (hx : 0 < X) (hp : a.P i ≤ 2*X) :
    period T (a.S i)/(X:ℝ) ≤ 2 * δ i := by
  rw [δ, ← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by positivity),mul_comm]
  exact_mod_cast (a.data i).scale.trans hp

end Series

end Carries
