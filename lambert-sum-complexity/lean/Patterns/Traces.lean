module
public import Mathlib.Combinatorics.SetFamily.Shatter
public import Mathlib.Data.Finset.Sort
public import Patterns.Transmission

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

namespace Words
open E257 Signal Prism
open scoped Classical
variable {A : Set ℕ} {k h m Z a d i b : ℕ}

def tuple (Z : ℕ) (p : Fin h ↪o ℕ) := ∀ i, (p i).Prime ∧ Z < p i

def table (A : Set ℕ) (a : ℕ) (p : Fin h ↪o ℕ) : Finset (Finset (Fin h)) :=
  univ.filter fun I => a * bulk (I.image p) ∈ A

def family (A : Set ℕ) (a h Z : ℕ) : Finset (Finset (Finset (Fin h))) :=
  univ.filter fun w => ∃ p : Fin h ↪o ℕ, tuple Z p ∧ table A a p = w

def Uniform (I : Finset (Finset (Fin h))) := ∃ i, ∀ u ∈ I, u.card = i

def Freedom (A : Set ℕ) (k m : ℕ) :=
  ∃ a ∈ Icc 1 (top k), ∃ h : ℕ, h + Ω a ≤ k ∧ ∃ I : Finset (Finset (Fin h)),
    I.card = m ∧ Uniform I ∧ ∀ Z, (family A a h Z).Shatters I

def bits (k m : ℕ) := (k+1)*((k+1)*m+1)

lemma uniform_layer {G : Finset (Finset (Finset (Fin h)))} (hh : h ≤ k)
    {I : Finset (Finset (Fin h))} (hs : G.Shatters I) (hi : (k+1)*m < I.card) :
    ∃ J : Finset (Finset (Fin h)), J.card = m ∧ Uniform J ∧ G.Shatters J := by
  have hmap (x) (_ : x ∈ I) : x.card ∈ range (k+1) := by
    have h : x.card ≤ h := (card_le_univ _).trans_eq (Fintype.card_fin _)
    exact mem_range.mpr (by omega)
  obtain ⟨i,_,hx⟩ := exists_lt_card_fiber_of_mul_lt_card_of_maps_to (f:=card) hmap
    (by rwa [card_range] : (range (k+1)).card*m < I.card)
  obtain ⟨J,hJ,hc⟩ := exists_subset_card_eq hx.le
  exact ⟨J,hc,⟨i,fun _ he => (mem_filter.mp (hJ he)).2⟩,hs.mono_right
    (hJ.trans (filter_subset _ _))⟩

lemma dimension_bound {G : Finset (Finset (Finset (Fin h)))} (hh : h ≤ k)
    (hc : ∀ I : Finset (Finset (Fin h)), I.card = m → Uniform I → ¬G.Shatters I) :
    G.card ≤ 2^bits k m := by
  let t := (k+1)*m
  have hv : G.vcDim ≤ t := by
    apply Finset.sup_le
    intro I hi
    by_contra! h'
    obtain ⟨J,hj,hj',hg⟩ := uniform_layer hh (mem_shatterer.mp hi) h'
    exact hc J hj hj' hg
  apply (card_le_card_shatterer G).trans
  apply card_shatterer_le_sum_vcDim.trans
  have he (i : ℕ) (hi : i ∈ Iic G.vcDim) :
      (Fintype.card (Finset (Fin h))).choose i ≤ 2^(k*t) := by
    rw [Fintype.card_finset,Fintype.card_fin]
    refine (Nat.choose_le_pow _ _).trans ?_
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul hh ((mem_Iic.mp hi).trans hv))
  apply (sum_le_sum he).trans
  rw [sum_const,smul_eq_mul,Nat.card_Iic]
  have h1 : G.vcDim+1 ≤ 2^(t+1) := by
    exact (Nat.add_le_add_right hv _).trans Nat.lt_two_pow_self.le
  refine (Nat.mul_le_mul_right _ h1).trans ?_
  rw [← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  change t+1+k*t ≤ (k+1)*(t+1)
  nlinarith

theorem family_mono (A : Set ℕ) (a h : ℕ) (hz : Z ≤ b) :
    family A a h b ⊆ family A a h Z := by
  intro w hw
  obtain ⟨_,p,hp,he⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨mem_univ _,p,fun i => ⟨(hp i).1,hz.trans_lt (hp i).2⟩,he⟩

theorem few (hn : ¬Freedom A k m) :
    ∀ᶠ Z : ℕ in atTop, ∀ a ∈ Icc 1 (top k), ∀ h : ℕ, h+Ω a ≤ k →
      (family A a h Z).card ≤ 2^bits k m := by
  have hf (a) (ha : a ∈ Icc 1 (top k)) (h) (hh : h ∈ range (k+1)) :
      ∀ᶠ Z : ℕ in atTop, h+Ω a ≤ k → (family A a h Z).card ≤ 2^bits k m := by
    have hu (I : Finset (Finset (Fin h))) :
        ∀ᶠ Z : ℕ in atTop, h+Ω a ≤ k → I.card = m → Uniform I → ¬(family A a h Z).Shatters I := by
      by_cases he : h+Ω a ≤ k ∧ I.card = m ∧ Uniform I
      · have hh' : ¬∀ Z, (family A a h Z).Shatters I := fun H =>
          hn ⟨a,ha,h,he.1,I,he.2.1,he.2.2,H⟩
        obtain ⟨Z,hZ⟩ := not_forall.mp hh'
        filter_upwards [eventually_ge_atTop Z] with z hz _ _ _ hs
        exact hZ (hs.mono_left (family_mono _ _ _ hz))
      · exact Eventually.of_forall fun _ hl hi hi' => (he ⟨hl,hi,hi'⟩).elim
    filter_upwards [eventually_all.mpr hu] with Z hz he
    exact dimension_bound (Nat.le_of_lt_succ (mem_range.mp hh)) fun I => hz I he
  have he := (eventually_all_finset (Icc 1 (top k))).mpr fun a ha =>
    (eventually_all_finset (range (k+1))).mpr (hf a ha)
  filter_upwards [he] with Z hZ a ha h hh
  exact hZ a ha h (mem_range.mpr (by omega)) hh

end Words

end Patterns
