module
public import Patterns.Signs

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

namespace Layer
open scoped Classical

abbrev Grid (r : ℕ) := Fin r → Bool → Finset ℕ
abbrev Corner (r : ℕ) := Fin r → Bool

variable {r : ℕ} {c : ℕ → Fin r} {T : Grid r} {V P Q : Finset ℕ}
def delta (T : Grid r) (c : ℕ → Fin r) (p : ℕ) : ℤ :=
  (if p ∈ T (c p) true then 1 else 0) - (if p ∈ T (c p) false then 1 else 0)

def eval (A : Finset ℕ → ℤ) (c : ℕ → Fin r) (P : Finset ℕ) (T : Grid r) :=
  ∑ V ∈ tiles P c, A V * ∏ p ∈ V, delta T c p

def row (T : Grid r) (x : Corner r) := univ.biUnion fun i => T i (x i)

def orientation (x : Corner r) : ℤ := ∏ i, sign (x i)

def inside (c : ℕ → Fin r) (P : Finset ℕ) (T : Grid r) :=
  ∀ i b, ∀ p ∈ T i b, p ∈ P ∧ c p = i

theorem inside.sub (h : inside c P T) (x : Corner r) : row T x ⊆ P := by
  intro p hp
  obtain ⟨i,_,hp⟩ := mem_biUnion.mp hp
  exact (h i _ p hp).1

theorem inside.mem (h : inside c P T) (x : Corner r) (p : ℕ) :
    p ∈ row T x ↔ p ∈ T (c p) (x (c p)) := by
  refine ⟨fun hp => ?_,fun hp => mem_biUnion.mpr ⟨_,mem_univ _,hp⟩⟩
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hp
  rwa [(h i _ p hi).2]

theorem orientation_abs (x : Corner r) : |orientation x| = 1 := by
  rw [orientation,abs_prod]
  exact prod_eq_one fun i _ => by cases h : x i <;> simp [sign]

theorem corner_sum (h : inside c P T) (hd : Disjoint P Q) (hv : V.card ≤ r) :
    (∑ x : Corner r, orientation x * (if V ⊆ row T x ∪ Q then (1:ℤ) else 0)) =
      if V ∈ tiles P c then ∏ p ∈ V, delta T c p else 0 := by
  let g (p : ℕ) (b : Bool) : ℤ := if p ∈ T (c p) b ∨ p ∈ Q then 1 else 0
  let w (i : Fin r) (b : Bool) := sign b * ∏ p ∈ V with c p = i, g p b
  have e (x : Corner r) : (if V ⊆ row T x ∪ Q then (1:ℤ) else 0) = ∏ p ∈ V, g p (x (c p)) := by
    split
    next hs =>
      symm
      exact prod_eq_one fun p hp => ite_eq_left (by
        simpa only [mem_union,h.mem] using hs hp)
    next hs =>
      obtain ⟨p,hp,hp'⟩ := not_subset.mp hs
      exact (prod_eq_zero hp (by simpa only [g,mem_union,h.mem,ite_eq_right_iff,
        one_ne_zero,or_false] using hp')).symm
  have e' (x : Corner r) : orientation x * (if V ⊆ row T x ∪ Q then (1:ℤ) else 0) =
      ∏ i, w i (x i) := by
    rw [e,orientation,← prod_fiberwise V c (fun p => g p (x (c p))), ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => congrArg (sign (x i) * ·) (prod_congr rfl fun p hp => ?_)
    rw [(mem_filter.mp hp).2]
  rw [sum_congr rfl (fun x _ => e' x), ← Fintype.prod_sum w]
  by_cases he : V.image c = univ
  · have hv' : V.card = r := le_antisymm hv (by simpa [he] using card_image_le (f:=c) (s:=V))
    have ht : cross c V := ⟨hv',he⟩
    have step (p) (hp : p ∈ V) : ∑ b, w (c p) b = delta T c p := by
      have ef : V.filter (fun q => c q = c p) = {p} := by
        ext q
        exact ⟨fun hq => mem_singleton.mpr (inj_cross ht (mem_filter.mp hq).1 hp
          (mem_filter.mp hq).2),fun hq => by rw [mem_singleton.mp hq]; exact mem_filter.mpr ⟨hp,rfl⟩⟩
      have hx (b) (hq : p ∈ Q) : p ∉ T (c p) b :=
        fun hp' => disjoint_left.mp hd (h _ _ p hp').1 hq
      by_cases hq : p ∈ Q
      · simp [w,ef,sign,g,delta,hq,hx _ hq]
      simp [w,ef,sign,g,delta,hq,sub_eq_add_neg]
    rw [← he,prod_image (inj_cross ht),prod_congr rfl step]
    split
    · rfl
    next hno =>
      obtain ⟨p,hp,hp'⟩ := not_subset.mp
        (fun hs => hno (mem_filter.mpr ⟨mem_powerset.mpr hs,ht⟩))
      have hx (b) : p ∉ T (c p) b := fun hp => hp' (h _ _ p hp).1
      exact prod_eq_zero hp (by simp [delta,hx])
  have hn : V ∉ tiles P c := fun hm => he (mem_filter.mp hm).2.2
  rw [ite_eq_right hn]
  obtain ⟨i,hi⟩ := not_forall.mp (fun hh => he (eq_univ_of_forall hh))
  have h0 : V.filter (fun p => c p = i) = ∅ :=
    filter_eq_empty_iff.mpr fun p hp e => hi (mem_image.mpr ⟨p,hp,e⟩)
  exact prod_eq_zero (mem_univ i) (by simp [w,h0,sign])

def minor (A : Finset ℕ → ℤ) (r : ℕ) (U : Finset ℕ) :=
  ∑ V ∈ U.powerset with V.card ≤ r, A V

lemma mixed (A : Finset ℕ → ℤ) (h : inside c P T) (hd : Disjoint P Q) :
    (∑ x : Corner r, orientation x * minor A r (row T x ∪ Q)) = eval A c P T := by
  let D := (P ∪ Q).powerset.filter (fun V => V.card ≤ r)
  have eq (x : Corner r) : minor A r (row T x ∪ Q) =
      ∑ V ∈ D, A V * (if V ⊆ row T x ∪ Q then (1:ℤ) else 0) := by
    have e : (row T x ∪ Q).powerset.filter (fun V => V.card ≤ r) =
        D.filter (fun V => V ⊆ row T x ∪ Q) := by
      ext V
      simp only [mem_filter,mem_powerset,D]
      exact ⟨fun v => ⟨⟨v.1.trans (union_subset_union_left (h.sub x)),v.2⟩,v.1⟩,
        fun v => ⟨v.2,v.1.2⟩⟩
    simp [minor,e,sum_filter]
  simp_rw [eq,mul_sum]
  rw [sum_comm]
  have step (V) (hv : V ∈ D) : (∑ x : Corner r, orientation x *
      (A V * (if V ⊆ row T x ∪ Q then (1:ℤ) else 0))) =
      if V ∈ tiles P c then A V * ∏ p ∈ V, delta T c p else 0 := by
    rw [← show A V * (if V ∈ tiles P c then ∏ p ∈ V, delta T c p else 0) =
        (if V ∈ tiles P c then A V * ∏ p ∈ V, delta T c p else 0) by simp,
      ← corner_sum h hd (mem_filter.mp hv).2,mul_sum]
    exact sum_congr rfl fun x _ => by ring
  have hsub : tiles P c ⊆ D := fun V hv => mem_filter.mpr
    ⟨mem_powerset.mpr ((mem_powerset.mp (mem_filter.mp hv).1).trans subset_union_left),
      (mem_filter.mp hv).2.1.le⟩
  rw [sum_congr rfl step,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hsub]
  rfl

end Layer

end Patterns
