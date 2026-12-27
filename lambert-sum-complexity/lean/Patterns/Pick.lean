module
public import Patterns.Sampling
public import Patterns.Row

@[expose] public section

/- Adapted from C. M. Hong (26 December 2026), Erdős Problem 257,
   Growing Prime-Factor Bounds with a Small Radix. Lean certificate,
   https://doi.org/10.5281/zenodo.25645461 (CC BY 4.0).
   Ported from Lean 4.29 to 4.36 and regrouped by topic. -/

namespace E257.Grid.Draw
open Finset Real Sieve
open scoped Classical
noncomputable section
variable {A : Set ℕ} {P : Scale} {b K H R t₀ t : ℕ} {β : ℝ}
variable {g : Grid A P K H R t₀ t β} {c : g.I}

def loss (A : Set ℕ) (b K : ℕ) {N : ℕ} (c : Fin N) (m : Fin N → ℕ) :=
  (∑ i ∈ univ.erase c, (F A (m i + K + 1) : ℝ)) + ∑ i, T A b (m i + K + 1)

theorem loss_nonneg (A : Set ℕ) (hb : 2 ≤ b) (K : ℕ) {N : ℕ} (c : Fin N)
    (m : Fin N → ℕ) : 0 ≤ loss A b K c m :=
  add_nonneg (sum_nonneg fun _ _ => (F_bound A _).1) (sum_nonneg fun _ _ => T_pos A hb _)

theorem total (d : Draw g c) (h : Delay g) (hx : Safe g) (hb : 2 ≤ b) :
    (∑ z ∈ d.S, loss A b K c (fun i => d.m i z)) ≤
    (g.N:ℝ)*price R g.M K*(1+mass b)*d.S.card := by
  unfold loss
  rw [sum_add_distrib,sum_comm,sum_comm (s:=d.S)]
  have h1 : (∑ i ∈ univ.erase c, ∑ z ∈ d.S, (F A (d.m i z + K + 1) : ℝ)) ≤
      (g.N:ℝ)*(price R g.M K*d.S.card) := by
    apply le_trans (sum_le_sum (fun i hi => d.off_mean h hx i (mem_erase.mp hi).1))
    rw [sum_const,nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ?_) (by unfold price; positivity)
    exact (card_le_card (erase_subset _ _)).trans (by simp)
  have h2 := sum_le_sum (s:=univ) (fun i _ => d.tail_mean h hx hb i)
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at h2

  exact (add_le_add h1 h2).trans (le_of_eq (by ring))

end
end E257.Grid.Draw

namespace E257.Grid.Sheet
open Finset Real Draw
open scoped Classical
noncomputable section
variable {A : Set ℕ} {P : Scale} {K H R t₀ t b C : ℕ} {β : ℝ}
variable {ι : Type} [Fintype ι] {g : Grid A P K H R t₀ t β}
variable (s : Sheet g ι)

theorem delay (h : Delay g) (x : ι) : Delay (s.atRow x) :=
  ⟨h.late,h.deep⟩

theorem strict_pick (G S : Finset ℕ) (sub : G ⊆ S) (f : ℕ → ℝ)
    (hn : ∀ i ∈ S, 0 ≤ f i) (x : ℝ) (h : ∑ i ∈ S, f i < G.card * x) :
    ∃ i ∈ G, f i < x := by
  by_contra! hx
  have h1 : ∑ _i ∈ G, x ≤ ∑ i ∈ G, f i := sum_le_sum hx
  rw [sum_const,nsmul_eq_mul] at h1
  exact (not_lt.mpr (h1.trans (sum_le_sum_of_subset_of_nonneg sub
    (fun i hi _ => hn i hi)))) h

theorem pick (h : Safe g) (hbig : 3 ≤ exp (log P.X/300)) (hd : Delay g)
    (hb : 2 ≤ b) {δ : ℝ} (hδ : 0 ≤ δ)
    (hp : 2*C*(g.M:ℝ)*price R g.M K*(1+mass b) < δ)
    (x₀ : ι) (c : g.I) :
    ∃ (d : ∀ x, Draw (s.atRow x) c) (z q : ℕ), (∀ x, z ∈ (d x).goodSet) ∧
      (∀ x, (d x).m c z+K+1 = g.a*s.v x*q) ∧
      (C:ℝ) * ∑ x, loss A b K c (fun i => (d x).m i z) < δ := by
  obtain ⟨S,d,Q,he,hm⟩ := s.sample h hbig c
  obtain ⟨G,hs,hg,hsub⟩ := s.common_good h c S d he x₀
  have hS : (0:ℝ) < S.card := by
    rw [← he x₀]
    exact_mod_cast card_pos.mpr (d x₀).col.classes.nonempty
  let f z := (C:ℝ) * ∑ x, loss A b K c (fun i => (d x).m i z)
  have hsum : ∑ z ∈ S, f z < G.card * δ := by
    have each (x : ι) : ∑ z ∈ S, loss A b K c (fun i => (d x).m i z) ≤
        (g.N:ℝ)*price R g.M K*(1+mass b)*S.card := by
      rw [← he x]
      exact (d x).total (s.delay hd x) (s.safe h x) hb
    unfold f
    rw [← mul_sum,sum_comm]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (sum_le_sum (s:=univ) (fun x _ => each x))
      (Nat.cast_nonneg _)) (lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right hg hδ))
    rw [sum_const,nsmul_eq_mul,card_univ]
    have hm' : (g.M:ℝ) = (Fintype.card ι:ℝ)*g.N := by exact_mod_cast s.count.symm
    have h1 := mul_lt_mul_of_pos_right hp hS
    rw [hm'] at h1
    linarith only [h1]
  obtain ⟨z,hz,hsum'⟩ := strict_pick G S hs f (fun _ _ =>
    mul_nonneg (Nat.cast_nonneg _) (sum_nonneg fun _ _ => loss_nonneg A hb _ _ _)) δ hsum
  exact ⟨d,z,Q z,fun x => hsub x hz,fun x => hm x z,hsum'⟩

end
end E257.Grid.Sheet
