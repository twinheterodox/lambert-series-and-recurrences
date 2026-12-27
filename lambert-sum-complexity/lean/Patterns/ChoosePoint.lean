module
public import Patterns.Remainder

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

/- Adapted from C. M. Hong's Lean certificate for Erdős Problem 257,
   https://doi.org/10.5281/zenodo.25645461 (CC BY 4.0), with a common
   sample, variable marker depth, and simultaneous independent bits. -/
namespace Signal
open E257 Sieve Real Grid.Draw
open scoped Classical
variable {A : Set ℕ} {a b n t D Z k P H L K : ℕ}
open CRT Prism
variable {s l M W₀ r₀ X j Q : ℕ}
variable {B : Bundle K H s l M Z W₀ r₀ (s/2)} {σ : B.Idx → Bool}
variable {g : Game A a t L X B σ} {z : ℕ} {T : ℝ}
namespace Trial
variable (d : Trial g T)

def atDepth (L j : ℕ) := if j = 0 then L else j

def bill (b : ℕ) (i : B.Idx) (z : ℕ) :=
  d.rest b i z + ∑ j ∈ range (K+1), tau (d.q i (atDepth L j) z)

def budget (b N K : ℕ) :=
  Grid.Draw.price 0 N K * (1+mass b) + ((K:ℝ)+1) * meanBound N (K+1)

theorem cost (h : Space g T) (hl : Late g) (hb : 2 ≤ b) (i : B.Idx) :
    ∑ z ∈ d.S, d.bill b i z ≤ budget b (rows B) K * d.S.card := by
  have hh : H ≤ depth T := by have := h.deep; omega
  have hL := g.low
  have hH := g.high
  have h1 : ∀ j ∈ range (K+1),
      ∑ z ∈ d.S, tau (d.q i (atDepth L j) z) ≤ meanBound (rows B) (K+1) * d.S.card := by
    intro j hj
    have hj' := mem_range.mp hj
    have mono (n : ℕ) (hn : n ≤ K+1) :
        meanBound (rows B) n * d.S.card ≤ meanBound (rows B) (K+1) * d.S.card := by
      unfold meanBound; gcongr
    unfold atDepth
    split
    · exact (d.col.short h.high (positive B) (Sum.inr i) (j:=1) one_pos (by omega)
        (d.bound h i (by omega) hH)).trans (mono 1 (by omega))
    · exact (d.col.short h.high (positive B) (Sum.inl i) (j:=j) (by omega) (by omega)
        (d.bound h i (by omega) (by omega))).trans (mono j hj'.le)
  have h2 := sum_le_sum h1
  rw [sum_const,nsmul_eq_mul,card_range,Nat.cast_add,Nat.cast_one,← mul_assoc] at h2
  unfold bill budget
  rw [sum_add_distrib,sum_comm (s:=d.S) (t:=range _),add_mul]
  exact add_le_add (d.remainder h hl hb i) h2

structure Choice (d : Trial g T) (b P z : ℕ) : Prop where
  rem : ∀ i, d.rest b i z ≤ 2^P
  legal : ∀ i j, 1 ≤ j → j ≤ K ∨ j = L →
    Squarefree (d.q i j z) ∧ Legal X P (d.q i j z)

theorem select (h : Space g T) (hl : Late g) (hc : Shield B) (hb : 2 ≤ b)
    (hp : (rows B:ℝ)*budget b (rows B) K < 2^P) : ∃ z, Choice d b P z := by
  have hS : (0:ℝ) < d.S.card := by exact_mod_cast card_pos.mpr d.col.classes.nonempty
  have hn (i : B.Idx) (z : ℕ) : 0 ≤ d.bill b i z := add_nonneg (d.nonneg hb i z)
    (sum_nonneg fun _ _ => by unfold tau; positivity)
  have ht : ∑ z ∈ d.S, ∑ i, d.bill b i z < d.goodSet.card * (2:ℝ)^P := by
    rw [sum_comm]
    apply lt_of_le_of_lt (sum_le_sum fun i _ => d.cost h hl hb i)
    apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_right (d.good h hc) (by positivity))
    rw [sum_const,nsmul_eq_mul,card_univ]
    have he : (rows B:ℝ) = 2*Fintype.card B.Idx := by simp [rows]
    have hh := mul_lt_mul_of_pos_right hp hS
    rw [he] at hh
    linarith only [hh]
  obtain ⟨z,hz,ht'⟩ := Grid.Sheet.strict_pick d.goodSet d.S (filter_subset _ _)
    (fun z => ∑ i, d.bill b i z) (fun z _ => sum_nonneg fun i _ => hn i z) _ ht
  have hi (i : B.Idx) : d.bill b i z ≤ 2^P :=
    (single_le_sum (f:=fun i => d.bill b i z) (fun i _ => hn i z) (mem_univ i)).trans ht'.le
  refine ⟨z,fun i => le_trans (le_add_of_nonneg_right
    (sum_nonneg fun _ _ => by unfold tau; positivity)) (hi i),?_⟩
  intro i j hj hj'
  obtain ⟨n,hn,he⟩ : ∃ n ∈ range (K+1), atDepth L n = j := by
    rcases hj' with h'|rfl
    · exact ⟨j,mem_range.mpr (by omega),ite_eq_right (by omega)⟩
    · exact ⟨0,mem_range.mpr (by omega),ite_eq_left rfl⟩
  refine d.legal h hc hz i hj (by have := g.low; have := g.high; omega) ?_
  rw [← he]
  exact (single_le_sum (f:=fun n => tau (d.q i (atDepth L n) z)) (fun _ _ => by
    unfold tau; positivity) hn).trans ((le_add_of_nonneg_left (d.nonneg hb i z)).trans (hi i))

end Trial
end Signal

end Patterns
