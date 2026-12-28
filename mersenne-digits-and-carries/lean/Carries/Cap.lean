module
public import Carries.Motion

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory
open scoped Classical

variable {K J D E P : ℕ} {t T : Cut → ℤ}

lemma change_hits (hd : 0 < D) (hj : J ∣ D) (ht : Val D t)
    (ha : ∀ d, d ∣ D → d ∣ J ∨ P ∣ d) (hp : 0 < P) :
    disagree t (fun u => t (part J (Nat.pos_of_dvd_of_pos hj hd) u)) ⊆ {u | Hits P u} := by
  intro u hu
  have hh := Nat.pos_of_dvd_of_pos hj hd
  change Hits P u
  by_contra hn
  apply hu
  apply ht
  intro d h
  have h0 := Nat.pos_of_dvd_of_pos h hd
  rw [hits_nat h0]
  constructor
  · intro h1
    rcases ha d h with hj'|hp'
    · exact (part_iff hh hj' u).mpr h1
    exact (hn (h1.of_dvd hp hp')).elim
  exact fun h1 => (part_hits hh u).of_dvd h0 h1

lemma separated {A : Set Cut} (hp : 0 < P) (hs : A ⊆ {u | Hits P u}) (hj : ¬ P ∣ J) :
    ∀ u ∈ A, u+(J:Cut) ∉ A := by
  intro u hu hv
  have he : res P hp u = 0 := (hs hu).choose_spec
  have hf : res P hp (u+J) = 0 := (hs hv).choose_spec
  rw [map_add,he,zero_add,map_natCast,ZMod.natCast_eq_zero_iff] at hf
  exact hj hf

lemma Stable.strip_bound (hs : Stable T K) (he : 0 < E)
    (ht : Val (K.factorial*E) t) {p} (hp : Nat.Prime p) (w : Cut) :
    moved T (strip K.factorial E p * w) ≤ 130 * mistake t T := by
  let J := strip K.factorial E p
  have hm := Nat.factorial_pos K
  have hd := Nat.mul_pos hm he
  have hj := strip_dvd K.factorial E p
  have hj' := strip_pos hm he p
  let g := fun u => t (part J hj' u)
  have hg : Val J g := fun _ _ h => congrArg (fun n : ℕ => t n) (part_val hj' h)
  obtain ⟨ha,hb⟩ := strip_power hp K E he
  have hx := Nat.zero_lt_of_lt ha
  have hu := change_hits hd hj ht (fun _ => strip_alt hm he hp) hx
  have hc : μ.real (disagree t g) ≤ 1/((K:ℝ)+1) := by
    apply (measureReal_mono hu).trans
    rw [hits_prob hx]
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast ha)
  have h1 : mistake t g ≤ 64*mistake t T := hs hd hj ht hg (separated hx hu hb) hc
  have h2 := moved_compare T g (J*w)
  rw [moved_fixed (hg.cyl hj') w] at h2
  have h3 := mistake_tri g t T
  rw [mistake_symm g t] at h3
  change moved T (J*w) ≤ _
  linarith

end Carries
