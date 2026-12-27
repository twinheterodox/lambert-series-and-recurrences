module
public import Patterns.Prepare

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

/- Adapted from C. M. Hong's Lean certificate for Erdős Problem 257,
   https://doi.org/10.5281/zenodo.25645461 (CC BY 4.0), with a common
   sample, variable marker depth, and simultaneous independent bits. -/
namespace Signal
open E257 Sieve Pool Real
open scoped Classical
variable {A : Set ℕ} {a b n t D Z k P H L K : ℕ}
open CRT Prism
variable {s l M W₀ r₀ X j Q : ℕ}
variable {B : Bundle K H s l M Z W₀ r₀ (s/2)} {σ : B.Idx → Bool}
variable {g : Game A a t L X B σ} {z : ℕ} {T : ℝ}
namespace Trial
variable (d : Trial g T)

def y (i : B.Idx) (j z : ℕ) := val (d.v i j) g.W z
def q (i : B.Idx) (j z : ℕ) := quotient (d.v i j) g.W z

theorem gcd_y (i : B.Idx) (j z : ℕ) :
    Nat.gcd (d.y i j z) g.W = Nat.gcd (d.v i j) g.W := Nat.gcd_add_mul_left_left _ _ _

theorem factor (i : B.Idx) (j z : ℕ) :
    d.y i j z = Nat.gcd (d.y i j z) g.W * d.q i j z := by
  rw [d.gcd_y]; exact val_factor _ _ _

theorem cop (i : B.Idx) (hj : 1 ≤ j) (hj' : j ≤ H) (z : ℕ) :
    (d.q i j z).Coprime g.W := by
  have hs := (g.facts hj hj' (d.residue i j z)).1.coprime g.pos
  change Nat.Coprime (d.y i j z / Nat.gcd (d.y i j z) g.W) g.W at hs
  rw [d.gcd_y] at hs
  exact hs

theorem prodpos (i : B.Idx) : 0 < bulk (B.path i) :=
  Nat.pos_of_dvd_of_pos (B.line i).dvd B.modpos

theorem signal {i : B.Idx} (hj : K < j) (hj' : j ≤ H) (z : ℕ) :
    d.m i z+j = Signal.small r₀ W₀ j * (if j = L then g.d i else 1) * d.q i j z := by
  obtain ⟨_,E,_,_,_,he,hE⟩ := g.facts (by omega) hj' (d.residue i j z)
  have h := d.factor i j z
  rw [hE hj] at he
  unfold y at h
  rw [he,d.identity] at h
  apply Nat.eq_of_mul_eq_mul_left (prodpos (B:=B) i)
  exact h.trans (by ac_rfl)

def Shield (B : Bundle K H s l M Z W₀ r₀ (s/2)) :=
  ∀ p : ℕ, p.Prime → p ≤ 2 * rows B * H → p ∣ W₀

theorem is_rough (h : Space g T) (hc : Shield B) (i : B.Idx) (hj : 1 ≤ j) (hj' : j ≤ H)
    (hz : z ∈ d.S) : rough (exp (edge (rows B) H*T)) (d.q i j z) := by
  have hh : H ≤ depth T := by have := h.deep; omega
  have he : exp (edge (rows B) H*T) = Sieve.Z T (rows B) (depth T) H := by
    rw [Sieve.Z,cut,divisor_low hh,edge]; congr 1; ring
  rw [he]
  intro p hp hd
  have hpW := hp.coprime_iff_not_dvd.mp ((d.cop i hj hj' z).of_dvd_left hd)
  have hl : 2*rows B*j < p := by
    by_contra! hle
    exact hpW (((hc p hp (hle.trans (Nat.mul_le_mul_left _ hj'))).trans B.first_dvd).trans
      (dvd_mul_right _ _))
  by_contra! hu
  exact d.col.avoids (Sum.inl i) j hj (hj'.trans hh) z hz p hp hd hl
    (hu.trans (Z_anti (zero_lt_one.trans h.high) (positive B) (depth_pos h.high) hj hj'))

theorem bound (h : Space g T) (i : B.Idx) (hj : 1 ≤ j) (hj' : j ≤ H) :
    Bounded d.S T (d.v i j) g.W :=
  d.bounded _ _ hj ((Nat.cast_le.mpr hj').trans h.root)

def active (B : Bundle K H s l M Z W₀ r₀ (s/2)) := (univ : Finset B.Idx) ×ˢ Icc 1 H
def goodSet := d.S.filter fun z => ∀ p ∈ active B, clean ∅ (d.q p.1 p.2 z)

theorem good (h : Space g T) (hc : Shield B) :
    (d.S.card:ℝ)/2 ≤ d.goodSet.card := by
  have he : 1 ≤ exp (edge (rows B) H*T) := by
    have := h.high; apply one_le_exp; unfold edge; positivity
  refine keep_mixed (T:=T) d.col.classes (exp_pos _).le (fun _ => g.W)
    (fun _ => g.pos) he (active B) (fun p => d.v p.1 p.2) ?_ ?_ ?_
  · rintro ⟨i,j⟩ hp
    obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_product.mp hp).2
    exact d.bound h i h1 h2
  · rintro ⟨i,j⟩ hp z hz
    obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_product.mp hp).2
    exact d.is_rough h hc i h1 h2 hz
  · rw [active,card_product,card_univ,Nat.card_Icc,Nat.add_sub_cancel]
    exact h.cost

end Trial
end Signal

end Patterns
