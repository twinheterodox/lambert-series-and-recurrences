module
public import Patterns.Divisor

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

namespace Layer
open scoped Classical
variable {r : ℕ} {c c' : ℕ → Fin r} {P Q : Finset ℕ} {T : Grid r}

def splitGrid (c : ℕ → Fin r) (P u : Finset ℕ) : Grid r := fun i b =>
  P.filter fun p => c p = i ∧ decide (p ∈ u) = b

lemma split_inside (u) : inside c P (splitGrid c P u) :=
  fun _ _ _ hp => ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.1⟩

lemma split_eval (A : Finset ℕ → ℤ) (u) :
    eval A c P (splitGrid c P u) = ∑ V ∈ tiles P c, A V * character V u := by
  refine sum_congr rfl fun V hV => congrArg (A V * ·) (prod_congr rfl fun p hp => ?_)
  have hp' := mem_powerset.mp (mem_filter.mp hV).1 hp
  by_cases hu : p ∈ u <;> simp [delta,atom,splitGrid,hp',hu]

lemma more (A : Finset ℕ → ℤ) (ht : inside c P T) (hp : P ⊆ Q)
    (he : ∀ p ∈ P, c' p = c p) :
    eval A c' Q T = eval A c P T := by
  have hm (V) (hv : V ⊆ P) : V ∈ tiles Q c' ↔ V ∈ tiles P c := by
    have eq : V.image c' = V.image c := image_congr (fun p h => he p (hv h))
    simp [tiles,cross,eq,hv,hv.trans hp]
  have sub : tiles P c ⊆ tiles Q c' :=
    fun V hv => (hm V (mem_powerset.mp (mem_filter.mp hv).1)).mpr hv
  unfold eval
  symm
  refine (sum_congr (s₂:=tiles P c) (g:=fun V => A V * ∏ p ∈ V, delta T c' p) rfl
    (fun V hv => congrArg (A V * ·) (prod_congr rfl fun p h => ?_))).trans (sum_subset sub ?_)
  · simp only [delta,he p (mem_powerset.mp (mem_filter.mp hv).1 h)]
  intro V hv hne
  obtain ⟨p,hp,hp'⟩ := not_subset.mp (fun h => hne ((hm V h).mp hv))
  have hx (b) : p ∉ T (c' p) b := fun h => hp' (ht _ _ p h).1
  rw [prod_eq_zero hp (by simp [delta,hx]),mul_zero]

def addRow (T : Grid r) (i : Fin r) (D : Bool → Finset ℕ) : Grid r :=
  fun j b => if j = i then T j b ∪ D b else T j b

theorem inside.addRow {D : Bool → Finset ℕ} {i : Fin r} (ht : inside c P T)
    (h : ∀ p ∈ P, c' p = c p) (hd : ∀ b, ∀ p ∈ D b, c' p = i) :
    inside c' (P ∪ D true ∪ D false) (Layer.addRow T i D) := by
  intro j b p hp
  unfold Layer.addRow at hp
  have step (h' : p ∈ T j b) : p ∈ P ∪ D true ∪ D false ∧ c' p = j :=
    ⟨mem_union_left _ (mem_union_left _ (ht j b p h').1),
      (h p (ht j b p h').1).trans (ht j b p h').2⟩
  split at hp
  next he =>
    rcases mem_union.mp hp with h'|h'
    · exact step h'
    exact ⟨by cases b <;> simp [h'],(hd _ _ h').trans he.symm⟩
  exact step hp

variable {G : Type} [Fintype G] [Nonempty G]

theorem retain (A : Finset ℕ → ℤ) (c : ℕ → Fin r) (i : Fin r) (Q : Finset ℕ)
    (U : G → Grid r)
    (hc : ∀ p, c p ≠ i → ∀ u, delta (U u) c p = delta T c p)
    (ha : ∀ p, c p = i → ∑ u, delta (U u) c p = ∑ _ : G, delta T c p) :
    ∃ u, |eval A c Q T| ≤ |eval A c Q (U u)| := by
  have one (V) (hv : V ∈ tiles Q c) :
      ∑ u, (∏ p ∈ V, delta (U u) c p) = ∑ _ : G, ∏ p ∈ V, delta T c p := by
    have ht := (mem_filter.mp hv).2
    obtain ⟨p,hp,hi⟩ := mem_image.mp (show i ∈ V.image c by rw [ht.2]; simp)
    have e (u) : (∏ q ∈ V, delta (U u) c q) =
        delta (U u) c p * ∏ q ∈ V.erase p, delta T c q := by
      rw [← mul_prod_erase _ _ hp]
      refine congrArg (_ * ·) (prod_congr rfl fun q hq => hc q (fun he => ?_) u)
      exact (mem_erase.mp hq).1 (inj_cross ht (mem_erase.mp hq).2 hp (he.trans hi.symm))
    simp_rw [e]
    rw [← sum_mul,ha p hi,sum_mul]
    simp_rw [mul_prod_erase V (delta T c) hp]
  have e : ∑ u, eval A c Q (U u) = ∑ _ : G, eval A c Q T := by
    unfold eval
    rw [sum_comm,sum_comm (s:=univ)]
    exact sum_congr rfl fun V hv => by rw [← mul_sum,one V hv,mul_sum]
  have e' : ∑ _ : G, |eval A c Q T| ≤ ∑ u, |eval A c Q (U u)| := by
    apply le_trans _ (abs_sum_le_sum_abs _ _)
    rw [e]
    simp
  obtain ⟨u,_,hu⟩ := exists_le_of_sum_le univ_nonempty e'
  exact ⟨u,hu⟩

def reps (d : G → Finset ℕ) (e : G ≃ G) (u : G) (b : Bool) :=
  if b then d u else d (e u)

lemma correction (A : Finset ℕ → ℤ) (ht : inside c P T) (i : Fin r)
    (d : G → Finset ℕ) (e : G ≃ G) (hd : ∀ u, Disjoint P (d u)) :
    ∃ u, ∃ c' : ℕ → Fin r, ∀ D, D = reps d e u →
      inside c' (P ∪ D true ∪ D false) (addRow T i D) ∧
      |eval A c P T| ≤ |eval A c' (P ∪ D true ∪ D false) (addRow T i D)| := by
  let k (p) := if p ∈ P then c p else i
  let Q := P ∪ univ.biUnion d
  have sub : P ⊆ Q := subset_union_left
  have kp (p) (hp : p ∈ P) : k p = c p := ite_eq_left hp
  have kd (u) (p) (hp : p ∈ d u) : k p = i :=
    ite_eq_right (fun h => disjoint_left.mp (hd u) h hp)
  let U (u) := addRow T i (reps d e u)
  have hc (p) (hp : k p ≠ i) (u) : delta (U u) k p = delta T k p := by
    simp [delta,U,addRow,hp]
  have ha (p) (hp : k p = i) : ∑ u, delta (U u) k p = ∑ _ : G, delta T k p := by
    by_cases hp' : p ∈ P
    · have hm (u) : p ∉ d u := disjoint_left.mp (hd u) hp'
      simp [delta,U,hp,addRow,reps,hm]
    have hm (b) : p ∉ T i b := fun h => hp' (ht _ _ p h).1
    have eq := Equiv.sum_comp e (fun u => if p ∈ d u then (1:ℤ) else 0)
    simp [delta,U,hp,addRow,reps,hm,sum_sub_distrib,eq]
  obtain ⟨u,hu⟩ := retain (T:=T) A k i Q U hc ha
  refine ⟨u,k,fun D hD => ?_⟩
  subst D
  have kd' (b) (p) (h : p ∈ reps d e u b) : k p = i := by
    cases b
    · exact kd (e u) p h
    exact kd u p h
  have hi := ht.addRow kp kd'
  refine ⟨hi,?_⟩
  have sub' : P ∪ reps d e u true ∪ reps d e u false ⊆ Q := by
    have ss (v) : d v ⊆ Q := fun p hp => mem_union_right _ (mem_biUnion.mpr ⟨v,mem_univ _,hp⟩)
    exact union_subset (union_subset sub (ss u)) (ss (e u))
  rw [more A ht sub kp,more A hi sub' (fun _ _ => rfl)] at hu
  exact hu

end Layer

end Patterns
