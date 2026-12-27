module
public import Patterns.Plateau

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

open scoped Classical
namespace Layer

def sign (b : Bool) : ℤ := if b then 1 else -1

def atom (u : Finset ℕ) (p : ℕ) : ℤ := if p ∈ u then 1 else -1

def character (V u : Finset ℕ) : ℤ := ∏ p ∈ V, atom u p

variable {V W P : Finset ℕ} {p : ℕ}

private lemma flip_mul (u : Finset ℕ) :
    character V (symmDiff u {p}) = (if p ∈ V then -1 else 1) * character V u := by
  have h (q : ℕ) : atom (symmDiff u {p}) q =
      (if q = p then -1 else 1) * atom u q := by
    by_cases hq : q = p
    · subst q
      by_cases hp : p ∈ u <;> simp [atom,mem_symmDiff,hp]
    simp [atom,mem_symmDiff,hq]
  simp only [character,h,prod_mul_distrib,prod_ite_eq']

private lemma off {p : ℕ} (hp : p ∈ P) (hv : p ∈ V) (hw : p ∉ W) :
    ∑ u ∈ P.powerset, character V u * character W u = 0 := by
  refine sum_involution (fun u _ => symmDiff u {p}) ?_ ?_ ?_ ?_
  · intro u _
    simp [flip_mul,hv,hw]
  · intro u _ _ h
    have h' : p ∈ symmDiff u {p} ↔ p ∈ u := by rw [h]
    simp [mem_symmDiff] at h'
  · intro u hu
    exact mem_powerset.mpr fun q hq => (mem_symmDiff.mp hq).elim
      (fun x => mem_powerset.mp hu x.1) (fun x => mem_singleton.mp x.1 ▸ hp)
  intro u _
  ext q
  simp only [mem_symmDiff]
  tauto

lemma orthogonal (hV : V ⊆ P) (hW : W ⊆ P) :
    ∑ u ∈ P.powerset, character V u * character W u =
      if V = W then (P.powerset.card:ℤ) else 0 := by
  by_cases he : V = W
  · subst W
    have h (u) : character V u * character V u = 1 := by
      rw [character,← prod_mul_distrib]
      exact prod_eq_one fun p _ => by unfold atom; split <;> norm_num
    simp [h]
  rw [ite_eq_right he]
  by_cases hv : V ⊆ W
  · obtain ⟨p,hp,hp'⟩ := not_subset.mp (fun hw => he (Subset.antisymm hv hw))
    simp_rw [mul_comm (character V _)]
    exact off (hW hp) hp hp'
  obtain ⟨p,hp,hp'⟩ := not_subset.mp hv
  exact off (hV hp) hp hp'

theorem big_signs (A : Finset ℕ → ℤ) (D : Finset (Finset ℕ))
    (hd : ∀ V ∈ D, V ⊆ P) :
    ∃ u ∈ P.powerset, (∑ V ∈ D, A V ^ 2) ≤
      (∑ V ∈ D, A V * character V u)^2 := by
  apply exists_le_of_sum_le (s:=P.powerset) (f:=fun _ => ∑ V ∈ D, A V ^ 2)
    (g:=fun u => (∑ V ∈ D, A V * character V u)^2) (⟨∅,mem_powerset.mpr (empty_subset _)⟩)
  apply le_of_eq
  simp only [sq,sum_mul,mul_sum]
  rw [sum_comm, sum_comm (s:=P.powerset)]
  refine sum_congr rfl fun V hv => ?_
  rw [sum_comm (s:=P.powerset) (t:=D)]
  have h (W) (hw : W ∈ D) : ∑ u ∈ P.powerset,
      A W * character W u * (A V * character V u) =
      A V * A W * (if V = W then (P.powerset.card:ℤ) else 0) := by
    rw [← orthogonal (hd V hv) (hd W hw),mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [sum_congr rfl h,sum_eq_single_of_mem V hv]
  · simp [mul_comm]
  · intro W _ hne
    simp [Ne.symm hne]

variable {f : ℕ → ℤ} {a r : ℕ} {E : Finset (Finset ℕ)} {Z y : ℝ} {B : Finset ℕ}

def cross (c : ℕ → Fin r) (V : Finset ℕ) := V.card = r ∧ V.image c = univ

def tiles (P : Finset ℕ) (c : ℕ → Fin r) := P.powerset.filter (cross c)

lemma inj_cross {c : ℕ → Fin r} (h : cross c V) : Set.InjOn c V :=
  card_image_iff.mp (by rw [h.2,h.1,card_univ,Fintype.card_fin])

theorem Family.color (h : Family f a r Z B y E) (hr : 0 < r) :
    ∃ c : ℕ → Fin r, E ⊆ tiles (E.biUnion id) c := by
  let i (V) (hv : V ∈ E) := equivFinOfCardEq (h.exactSize V hv)
  have alone (p : ℕ) : ∃ k : Fin r, ∀ V, ∀ hv : V ∈ E, ∀ hp : p ∈ V,
      i V hv ⟨p,hp⟩ = k := by
    by_cases hp : p ∈ E.biUnion id
    · obtain ⟨V,hv,hp⟩ := mem_biUnion.mp hp
      refine ⟨i V hv ⟨p,hp⟩,fun W hw hw' => ?_⟩
      have he : V = W := by
        by_contra hne
        exact disjoint_left.mp (h.separate V hv W hw hne) hp hw'
      subst W
      rfl
    exact ⟨⟨0,hr⟩,fun W hw hw' => (hp (mem_biUnion.mpr ⟨W,hw,hw'⟩)).elim⟩
  choose c hc using alone
  refine ⟨c,fun V hv => mem_filter.mpr ⟨mem_powerset.mpr
    (fun p hp => mem_biUnion.mpr ⟨V,hv,hp⟩),h.exactSize V hv,eq_univ_of_forall ?_⟩⟩
  intro k
  obtain ⟨⟨p,hp⟩,he⟩ := (i V hv).surjective k
  exact mem_image.mpr ⟨p,hp,(hc p V hv hp).symm.trans he⟩

theorem Family.large (h : Family f a r Z B y E) (hr : 0 < r) :
    ∃ (c : ℕ → Fin r) (u : Finset ℕ), (E.card:ℤ) ≤
      (∑ V ∈ tiles (E.biUnion id) c, coeff f a V * character V u)^2 := by
  obtain ⟨c,hc⟩ := h.color hr
  obtain ⟨u,_,hu⟩ := big_signs (P:=E.biUnion id) (coeff f a) (tiles (E.biUnion id) c)
    (fun V hv => mem_powerset.mp (mem_filter.mp hv).1)
  refine ⟨c,u,le_trans ?_ hu⟩
  have he : (E.card:ℤ) = ∑ _ ∈ E, (1:ℤ) := by simp
  rw [he]
  refine le_trans (sum_le_sum (g:=fun V => coeff f a V ^ 2) ?_)
    (sum_le_sum_of_subset_of_nonneg hc (fun _ _ _ => sq_nonneg _))
  intro V hv
  have := sq_pos_of_ne_zero (h.signal V hv)
  omega

end Layer

end Patterns
