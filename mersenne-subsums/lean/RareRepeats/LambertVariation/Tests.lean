module

public import RareRepeats.LambertVariation.Faces

@[expose] public section
noncomputable section
namespace LambertVariation.Cube
open Finset Real Filter
open scoped Classical

def wins (f : ℕ → ℤ) (E : Finset ℕ) (r : ℕ → ℕ) (z : ℝ) :=
  (Icc 1 ⌊exp z⌋₊).filter fun n =>
    n * side E r ≤ ⌊exp z⌋₊ ∧ ¬(2:ℤ) ∣ corners f E r n

def Rare (f : ℕ → ℤ) (E : Finset ℕ) (r : ℕ → ℕ) :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ z : ℝ in atTop, ((wins f E r z).card:ℝ) ≤ exp ((1-δ)*z)

def Good (f : ℕ → ℤ) (E : Finset ℕ) :=
  E = ∅ ∨ ∀ m : ℕ, 0 < m → ¬Rare f E (fun _ => m)

variable {E S : Finset ℕ} {r u : ℕ → ℕ} {p n : ℕ} {f : ℕ → ℤ} {z : ℝ}

theorem count (he : primes E) (hs : S ⊆ E) (h : ∀ p ∈ S, u p ∣ r p) :
    (wins f E r z).card ≤ side E r * (wins f S u z).card := by
  let B := wins f S u z
  have sub : wins f E r z ⊆ (Icc 1 (side E r)).biUnion (fun l => B.image (· / l)) := by
    intro n hn
    obtain ⟨hn,hb,ho⟩ := mem_filter.mp hn
    have hn' := (mem_Icc.mp hn).1
    obtain ⟨l,hl,hw,hg⟩ := shorten he hs h ho
    have hp := (he.subset hs).pos u
    have hx : n*l * side S u ≤ ⌊exp z⌋₊ := by
      rw [mul_assoc]
      exact (Nat.mul_le_mul_left _ hw).trans hb
    exact mem_biUnion.mpr ⟨l,mem_Icc.mpr ⟨hl,(Nat.le_mul_of_pos_right _ hp).trans hw⟩,
      mem_image.mpr ⟨n*l,mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.mul_pos hn' hl,
        (Nat.le_mul_of_pos_right _ hp).trans hx⟩,hx,hg⟩,Nat.mul_div_cancel _ hl⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  calc
    _ ≤ ∑ _l ∈ Icc 1 (side E r), B.card := sum_le_sum fun _ _ => card_image_le
    _ = _ := by simp [B]

theorem absorb (C : ℝ) {δ : ℝ} (h : 0 < δ) :
    ∀ᶠ z : ℝ in atTop, C*exp ((1-δ)*z) ≤ exp ((1-δ/2)*z) := by
  filter_upwards [eventually_ge_atTop (C/(δ/2))] with z hz
  have hc := (div_le_iff₀ (by positivity : 0 < δ/2)).mp hz
  rw [show (1-δ/2)*z=z*(δ/2)+(1-δ)*z by ring,exp_add]
  gcongr
  linarith [add_one_le_exp (z*(δ/2))]

theorem Rare.extend (h : Rare f S u) (he : primes E) (hs : S ⊆ E)
    (hr : ∀ p ∈ S, u p ∣ r p) : Rare f E r := by
  obtain ⟨δ,hd,h⟩ := h
  refine ⟨δ/2,by positivity,?_⟩
  filter_upwards [absorb (side E r) hd,h] with z hz hw
  have hh := count (z:=z) (f:=f) he hs hr
  exact le_trans (by exact_mod_cast hh :
    ((wins f E r z).card:ℝ) ≤ side E r*((wins f S u z).card:ℝ))
    ((mul_le_mul_of_nonneg_left hw (by positivity)).trans hz)

theorem Good.subset (h : Good f E) (he : primes E) (hs : S ⊆ E) : Good f S := by
  rcases h with h|h
  · exact .inl (by simpa [h] using hs)
  exact .inr fun m hm hr => h m hm (hr.extend he hs fun _ _ => dvd_refl _)

theorem common (f : ℕ → ℤ) (E : Finset ℕ) :
    ∃ m : ℕ, 0 < m ∧ ∀ S ⊆ E, ¬Good f S → primes S → Rare f S (fun _ => m) := by
  let T := E.powerset.filter (fun S => ¬Good f S)
  have h (S) (hS : S ∈ T) : ∃ m : ℕ, 0 < m ∧ Rare f S (fun _ => m) := by
    have hs := (mem_filter.mp hS).2
    unfold Good at hs
    push Not at hs
    exact hs.2
  choose! r hr using h
  refine ⟨∏ S ∈ T, r S,prod_pos (fun S hS => (hr S hS).1),?_⟩
  intro S hs hbad hp
  have hS : S ∈ T := mem_filter.mpr ⟨mem_powerset.mpr hs,hbad⟩
  exact (hr S hS).2.extend hp (Subset.refl _) (fun _ _ => dvd_prod_of_mem _ hS)

end LambertVariation.Cube
