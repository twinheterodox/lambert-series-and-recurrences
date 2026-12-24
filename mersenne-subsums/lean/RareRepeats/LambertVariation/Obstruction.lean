module

public import RareRepeats.LambertVariation.Delivery

@[expose] public section
noncomputable section
namespace LambertVariation.Cube
open Finset Real Filter
open scoped Classical

open Sieve

open Congruence
open Regime
variable {a K H b d t i j n r v : ℕ} {f : ℕ → ℤ}

variable {A : Sequence 2 f} {S : Source plain f} {C : Supply S 2 d}
  {U : Setup S.a (8*d) H} {E : Finset ℕ}

theorem incompatible (hf : ∀ v, f v = 0 ∨ f v = 1) (s : Setting A C 1 H)
    (hE : ∀ z, plain.ready i C.k E z → ¬ S.stop 2 C.t d z)
    (hs : Suitable E 0 v) (hv : S.reach 2 C.t d v)
    (hV : Far (wheel S.a 1 (8*d+1) H+H) v)
    (hu : U.train.size.Coprime v) (G : ℕ → Finset ℕ) (m : ℕ → ℕ)
    (hg : ∀ j ∈ Icc 1 (8*d), primes (G j) ∧ ¬Cover f (8*d) (G j))
    (hm : ∀ j ∈ Icc 1 (8*d), 0 < m j ∧
      ∀ D ⊆ G j, ¬Good f D → primes D → Rare f D (fun _ => m j))
    (ht : ∀ j ∈ Icc 1 (8*d), U.train.m j = block (G j) (m j)) : False := by
  have hh := s.high
  have h (j) (hj : j ∈ Icc 1 (8*d)) :=
    cheap (hg j hj).1 (margin_pos Nat.one_pos (show 0 < H by omega))
      (mem_Icc.mp hj).1 (hm j hj).2
  have read (b : Prop) : ∃ n, Report A d b n ∧ ∀ j ∈ Icc 1 (8*d),
      contribution f (U.hub.h j * U.train.m j) ≡ contribution f (n+j) [ZMOD (2:ℤ)^j] := by
    obtain ⟨τ,n,hd,hb,hx⟩ := delivery s hE hs hv hV hu (Thin.any h) b
    refine ⟨n,hd,?_⟩
    intro j hj
    obtain ⟨w,hw,hl,ha,hc,hy⟩ := hx j hj
    rw [ht _ hj] at ha hc hy ⊢
    exact predict hf (hg j hj).1 (hm j hj).1 (mem_Icc.mp hj).2 (hg j hj).2
      (fun h' => hb ⟨j,hj,h'⟩) hw hl ha hc hy
  obtain ⟨x,hx,hx'⟩ := read True
  obtain ⟨y,hy,hy'⟩ := read False
  exact (hx.equal hy fun j hj => (hx' j hj).symm.trans (hy' j hj)).mp trivial

def packing (f : ℕ → ℤ) (K L : ℕ) (I : Finset ℕ) :=
  ∃ G : ℕ → Finset ℕ, (∀ j ∈ I, primes (G j) ∧ ¬Cover f K (G j) ∧ ∀ p ∈ G j, L < p) ∧
    ∀ j ∈ I, ∀ i ∈ I, j ≠ i → Disjoint (G j) (G i)

theorem pack (K L : ℕ) (h : ∀ M, ∃ E, primes E ∧ (∀ p ∈ E, M < p) ∧ ¬Cover f K E)
    (I : Finset ℕ) : packing f K L I := by
  induction I using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅,by simp⟩
  | @insert j I hj ih =>
    obtain ⟨G,hG,hP⟩ := ih
    let M := (I.biUnion G).sup id
    obtain ⟨T,hT,hl,he⟩ := h (max L M)
    let B (i : ℕ) := if i = j then T else G i
    have h1 : B j = T := by simp [B]
    have h2 (i) (hi : i ∈ I) : B i = G i := by simp [B,show i ≠ j by rintro rfl;contradiction]
    have h3 (i) (hi : i ∈ I) : Disjoint (B j) (B i) := by
      rw [h1,h2 i hi]
      exact disjoint_left.mpr fun p hp hi' => (hl p hp).not_ge
        (le_max_of_le_right (show id p ≤ M from le_sup (mem_biUnion.mpr ⟨i,hi,hi'⟩)))
    refine ⟨B,?_,?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi0
      · rw [h1]
        exact ⟨hT,he,fun _ hp => lt_of_le_of_lt (le_max_left _ _) (hl _ hp)⟩
      rw [h2 _ hi0]
      exact hG _ hi0
    intro i hi k hk hn
    rcases mem_insert.mp hi with rfl | hi0
    · exact h3 k ((mem_insert.mp hk).resolve_left hn.symm)
    rcases mem_insert.mp hk with rfl | hk0
    · exact (h3 i hi0).symm
    rw [h2 _ hi0,h2 _ hk0]
    exact hP _ hi0 _ hk0 hn

end LambertVariation.Cube
