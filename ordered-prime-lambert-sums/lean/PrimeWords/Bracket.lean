module

public import PrimeWords.Block

@[expose] public section
noncomputable section
namespace PrimeWords
open Finset

namespace Screen
open CoprimeSums.Sieve
variable {w v : Weight} {r s E F : ℝ} {S T : Finset ℕ} {B : ℕ → Finset ℕ}


def Bracket (B : ℕ → Finset ℕ) (S : Finset ℕ) (δ E : ℝ) :=
  ∃ w v r s, Layer S w r E ∧ Layer S v s E ∧
    |r-V id B S| ≤ δ*V id B S ∧ |s-V id B S| ≤ δ*V id B S ∧
    ∀ t, v t ≤ clean B S t ∧ clean B S t ≤ w t

theorem Layer.mono (h : Layer S w r E) (he : E ≤ F) : Layer S w r F := by
  intro T v s e a g
  exact (h a g).mono (by rfl) (mul_le_mul_of_nonneg_right he g.nn)

theorem Layer.add (h : Layer S w r E) (g : Layer S v s F) : Layer S (w+v) (r+s) (E+F) := by
  intro T u q e a m
  rw [add_mul,add_mul,add_mul]
  exact (h a m).add (g a m)

theorem Layer.sub (h : Layer S w r E) (g : Layer S v s F) : Layer S (w-v) (r-s) (E+F) := by
  intro T u q e a m
  rw [sub_mul,sub_mul,add_mul]
  exact (h a m).sub (g a m)

theorem clean_union (B : ℕ → Finset ℕ) (S T : Finset ℕ) (t : ℕ) :
    clean B (S ∪ T) t = clean B S t * clean B T t := by
  have hh : (∀ i ∈ S ∪ T, t%i ∉ B i) ↔ (∀ i ∈ S, t%i ∉ B i) ∧ (∀ i ∈ T, t%i ∉ B i) :=
    ⟨fun h => ⟨fun i hi => h i (mem_union_left _ hi),fun i hi => h i (mem_union_right _ hi)⟩,
     fun h i hi => (mem_union.mp hi).elim (h.1 i) (h.2 i)⟩
  unfold clean
  rw [if_congr hh rfl rfl]
  split_ifs <;> first | norm_num; done | tauto

theorem lower_point {x y a b c e : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : b ≤ x ∧ x ≤ a) (g : e ≤ y ∧ y ≤ c) :
    b*c + a*(e-c) ≤ x*y ∧ x*y ≤ a*c := by
  have ha := hx.trans h.2
  constructor
  · nlinarith [mul_le_mul_of_nonneg_right h.1 (hy.trans g.2),
      mul_le_mul_of_nonneg_left g.1 ha,
      mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr g.2)]
  exact mul_le_mul h.2 g.2 hy ha

theorem rate {x y a b c e δ ε : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hd : δ ≤ 1)
    (ha : |a-x| ≤ δ*x) (hb : |b-x| ≤ δ*x)
    (hc : |c-y| ≤ ε*y) (he : |e-y| ≤ ε*y) :
    |a*c-x*y| ≤ (δ+6*ε)*(x*y) ∧ |b*c+a*(e-c)-x*y| ≤ (δ+6*ε)*(x*y) := by
  have bound {t : ℝ} (h : |t-x| ≤ δ*x) : |t| ≤ 2*x := by
    have := abs_le.mp h
    apply abs_le.mpr
    constructor <;> nlinarith
  have first {t : ℝ} (h : |t-x| ≤ δ*x) : |t*c-x*y| ≤ δ*x*y + (2*x)*(ε*y) := by
    rw [show t*c-x*y = (t-x)*y + t*(c-y) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_nonneg hy,abs_mul]
    exact add_le_add (mul_le_mul_of_nonneg_right h hy)
      (mul_le_mul (bound h) hc (abs_nonneg _) (by positivity))
  have last : |a*(e-c)| ≤ 2*x*(ε*y+ε*y) := by
    rw [abs_mul,show e-c=e-y-(c-y) by ring]
    exact mul_le_mul (bound ha) ((abs_sub _ _).trans (add_le_add he hc))
      (abs_nonneg _) (by positivity)
  constructor
  · have h := mul_nonneg hx ((abs_nonneg _).trans hc)
    linarith [first ha]
  rw [add_sub_right_comm]
  exact (abs_add_le _ _).trans ((add_le_add (first hb) last).trans (le_of_eq (by ring)))

theorem Bracket.mul {δ ε : ℝ} (h : Bracket B S δ E) (g : Bracket B T ε F)
    (a : Apart S T) (dis : Disjoint S T) (hd : δ ≤ 1) (hs : Valid id B S) (ht : Valid id B T)
    (hE : 0 ≤ E) (hF : 0 ≤ F) :
    Bracket B (S ∪ T) (δ+6*ε) (3*E*F) := by
  obtain ⟨u,v,r,s,U,V',r',s',b⟩ := h
  obtain ⟨x,y,p,q,X,Y,p',q',c⟩ := g
  refine ⟨u*x,v*x+u*(y-x),r*p,s*p+r*(q-p),Layer.mono (U.mul X a) (by nlinarith),
    Layer.mono (Layer.add (V'.mul X a) (U.mul (Y.sub X) a)) (le_of_eq (by ring)),?_⟩
  rw [show V id B (S ∪ T) = V id B S * V id B T from prod_union dis]
  have hh := rate hs.bounds.1.le ht.bounds.1.le hd r' s' p' q'
  refine ⟨hh.1,hh.2,fun t => ?_⟩
  rw [clean_union]
  exact lower_point (clean_bounds _ _ _).1 (clean_bounds _ _ _).1 (b t) (c t)


end Screen

end PrimeWords
