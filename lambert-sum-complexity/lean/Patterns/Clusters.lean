module
public import Patterns.Preimages

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

namespace Prism
open E257.Box
open scoped Classical
variable {ι : Type*} [Fintype ι] {K c m j R a : ℕ} {u : ℝ} {B Λ h : ℤ} {g v : ι → ℤ}
variable {s t : StringAt ι K}

def cluster (F : Finset (StringAt ι K)) (f : StringAt ι K → ℤ) (y : ℤ) :=
  F.filter fun t => f t = y

lemma exact_card (hb : Basis g B Λ) (hgap : Gap ι K m Λ)
    (hs : s ∈ trim ι K c m R u) (hv : error v R) (hm : 2*R ≤ m)
    (hj : j ≤ K) (hh : h = j*B + dot g v) (ha : (a:ℤ) = 2*K+2-2*j)
    {f : StringAt ι K → ℤ} (hf : ∀ x y, f x = f y ↔ proj K m B h g x = proj K m B h g y) :
    (cluster (full ι K c m) f (f s)).card = 2^(options c a s).card := by
  have eq : cluster (full ι K c m) f (f s) = (options c a s).powerset.image (mask a v s) := by
    ext t
    constructor
    · intro ht
      obtain ⟨ht,he⟩ := mem_filter.mp ht
      obtain ⟨D,hd,hy⟩ := recover hb hgap hs ht hv hm hj hh ha ((hf s t).mp he.symm)
      exact mem_image.mpr ⟨D,mem_powerset.mpr hd,hy⟩
    · intro ht
      obtain ⟨D,hd,rfl⟩ := mem_image.mp ht
      exact mem_filter.mpr ⟨allowed hs hv hm (mem_powerset.mp hd),(hf _ _).mpr (same ha hh s D)⟩
  rw [eq,card_image_of_injective _ (unique ha v s),card_powerset]

structure Margin (K c L M : ℕ) (u : ℝ) : Prop extends Feasible K c u where
  lower : (L:ℝ) ≤ 2*c - (8*u*c+2)
  upper : 2*c + (8*u*c+2) ≤ (M:ℝ)

variable {L M : ℕ}

theorem estimate (hz : Margin K c L M u) (hb : Basis g B Λ) (hgap : Gap ι K m Λ)
    (hv : error v R) (hm : 4*(Fintype.card ι*places K+1)*(2*R) ≤ m)
    (hj : 1 ≤ j) (hj' : j ≤ K) (hh : h = j*B + dot g v)
    {f : StringAt ι K → ℤ} (hf : ∀ x y, f x = f y ↔ proj K m B h g x = proj K m B h g y) :
    let T := trim ι K c m R u
    (∀ x ∈ T, (cluster T f (f x)).card ≤ 2^M) ∧
    2^L * (T.image f).card ≤ 4*T.card := by
  intro T
  let a := 2*(K+1-j)
  have ha : (a:ℤ) = 2*K+2-2*j := by unfold a; omega
  have he (x) (hx : x ∈ T) : 2^L ≤ (cluster (full ι K c m) f (f x)).card ∧
      (cluster (full ι K c m) f (f x)).card ≤ 2^M := by
    rw [exact_card hb hgap hx hv (le_trans (Nat.le_mul_of_pos_left _ (by positivity : 0 < 4*(Fintype.card ι*places K+1))) hm) hj' hh ha hf]
    have h := (mem_filter.mp hx).2.1 a (mem_Icc.mpr (by unfold a; omega))
    change |((options c a x).card:ℝ) - 2*c| ≤ _ at h
    constructor <;> apply Nat.pow_le_pow_right (by decide) <;>
      rw [← Nat.cast_le (α:=ℝ)] <;> linarith [abs_le.mp h,hz.lower,hz.upper]
  constructor
  · intro x hx
    exact (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans (he x hx).2
  calc
    _ = ∑ _y ∈ T.image f, 2^L := by rw [sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm]
    _ ≤ ∑ y ∈ T.image f, (cluster (full ι K c m) f y).card := by
      apply sum_le_sum
      intro y hy
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
      exact (he x hx).1
    _ ≤ (full ι K c m).card := by
      rw [← card_biUnion]
      · exact card_le_card (biUnion_subset.mpr fun i _ => filter_subset _ _)
      intro i _ j _ hn
      exact disjoint_left.mpr fun _ h₁ h₂ =>
        hn ((mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2)
    _ ≤ _ := cost ι hz.toFeasible hm

#print axioms Patterns.Prism.estimate
end Prism

end Patterns
