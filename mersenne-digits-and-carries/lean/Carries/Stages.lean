module
public import Carries.Basic

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open scoped Classical
variable {s t : Finset ℕ} {n d : ℕ}

def Accurate (s : Finset ℕ) (i N : ℕ) : Prop :=
  ∃ a b : ℤ, 1 < b ∧ value s = (a:ℝ)/b ∧ 4*q N < 1/(b:ℝ)^i

theorem accurate (s : Finset ℕ) (i : ℕ) : ∀ᶠ N in atTop, Accurate s i N := by
  let r := ∑ d ∈ s, (1 / (2^d - 1) : ℚ)
  have hv : value s = (r:ℝ) := by simp [value, r, weight]
  have hr : (0:ℤ) < r.den := by exact_mod_cast r.den_pos
  have hd : (0:ℝ) < ↑((r.den:ℤ)*2) := by positivity
  have h := q_zero.const_mul 4
  rw [mul_zero] at h
  filter_upwards [h.eventually (gt_mem_nhds (show 0 < 1 / (↑((r.den:ℤ)*2):ℝ)^i by
    positivity))] with N hN
  refine ⟨r.num*2, (r.den:ℤ)*2, by omega, ?_, hN⟩
  rw [hv, Rat.cast_def]
  push_cast
  rw [mul_div_mul_right _ _ (by norm_num : (2:ℝ) ≠ 0)]

/-- Grow a finite selection by a nonempty block, leaving a gap before it. -/
structure Step (s t : Finset ℕ) (N : ℕ) : Prop where
  pos : 0 < N
  sub : s ⊆ t
  fresh : ∃ d, d ∈ t ∧ d ∉ s
  gap : ∀ d ∈ t, d ∉ s → N ≤ d

variable {S : ℕ → Finset ℕ} {P : ℕ → ℕ}

structure Tower (S : ℕ → Finset ℕ) (P : ℕ → ℕ) : Prop where
  mono : Monotone P
  step : ∀ i, Step (S i) (S (i+1)) (P i)
  close : ∀ i, Accurate (S i) i (P i)

def unionOf (S : ℕ → Finset ℕ) : Set ℕ := ⋃ i, (S i : Set ℕ)

theorem in_union (S : ℕ → Finset ℕ) (i : ℕ) : ↑(S i) ⊆ unionOf S :=
  Set.subset_iUnion (fun i => (S i : Set ℕ)) i

namespace Tower
variable (h : Tower S P)
include h

theorem grow : Monotone S := monotone_nat_of_le_succ fun i => (h.step i).sub

theorem lock (i : ℕ) (hd : d < P i) (hu : d ∈ unionOf S) : d ∈ S i := by
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hu
  change d ∈ S j at hj
  induction j with
  | zero => exact h.grow (Nat.zero_le i) hj
  | succ j ih =>
    by_cases hji : j < i
    · exact h.grow hji hj
    apply ih
    by_contra hno
    exact hd.not_ge ((h.mono (le_of_not_gt hji)).trans ((h.step j).gap d hj hno))

theorem upper (i : ℕ) : x (unionOf S) ≤ value (S i) + 4 * q (P i) :=
  tail_bound (fun _ hd hu => h.lock i (mem_range.mp hd) hu)

theorem lower (i : ℕ) : value (S i) < x (unionOf S) := by
  obtain ⟨d, hd, hn⟩ := (h.step i).fresh
  exact value_lt (h.step i).sub (in_union S (i+1)) hd hn
    ((h.step i).pos.trans_le ((h.step i).gap d hd hn))

theorem liouville : Liouville (x (unionOf S)) := by
  intro i
  obtain ⟨a,b,hb,hv,he⟩ := h.close i
  refine ⟨a,b,hb,?_,?_⟩
  · rw [← hv]
    exact (h.lower i).ne'
  rw [← hv, abs_of_pos (sub_pos.mpr (h.lower i))]
  linarith [h.upper i]

theorem infinite : (unionOf S).Infinite := by
  intro hf
  have hex : ∀ d ∈ hf.toFinset, ∃ i, d ∈ S i := by
    intro d hd
    exact Set.mem_iUnion.mp (hf.mem_toFinset.mp hd)
  choose! g hg using hex
  let i := hf.toFinset.sup g
  obtain ⟨d, hd, hn⟩ := (h.step i).fresh
  have hm := hf.mem_toFinset.mpr (in_union S (i+1) hd)
  exact hn (h.grow (le_sup (f := g) hm) (hg d hm))

end Tower

end Carries
