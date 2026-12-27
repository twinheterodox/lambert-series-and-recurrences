module
public import Patterns.Traces

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

namespace Words
open E257 Signal Prism
open scoped Classical
variable {A : Set ℕ} {k h m Z a d i b : ℕ}
variable {ι : Type} [Fintype ι] {p : ι → Finset ℕ} {G : Finset (ι → ℕ)}

def labels (p : ι → Finset ℕ) := univ.biUnion p
lemma labels_in {R : Finset ℕ} (hp : ∀ i, p i ⊆ R) : labels p ⊆ R := by
  intro x hx
  obtain ⟨i,_,h⟩ := mem_biUnion.mp hx
  exact hp i h

def positions (p : ι → Finset ℕ) (e : ↥(labels p) → Fin h) (i : ι) : Finset (Fin h) :=
  ((labels p).attach.filter fun x => x.val ∈ p i).image e

def code (p : ι → Finset ℕ) (a h : ℕ) :=
  (↥(labels p) → Fin h) × (↥a.divisors → Finset (Finset (Fin h)))

def codes (p : ι → Finset ℕ) (A : Set ℕ) (a h Z : ℕ) : Finset (code p a h) :=
  univ ×ˢ Fintype.piFinset fun d : ↥a.divisors => family A d.val h Z

def decode (p : ι → Finset ℕ) (a h : ℕ) (w : code p a h) (i : ι) : ℕ :=
  (∑ U ∈ (univ \ positions p w.1 i).powerset, ∑ d : ↥a.divisors,
    if U ∈ w.2 d then (1:ℤ) else 0).toNat

lemma equation (A : Set ℕ) {R : Finset ℕ} (hR : primes Z R) (ha : 0 < a) (hz : a ≤ Z)
    (f : Fin h ↪o ℕ) (hf : univ.image f = R) (J : Finset (Fin h)) :
    count A (a * bulk (R \ J.image f)) =
      (∑ U ∈ (univ \ J).powerset, ∑ d : ↥a.divisors,
        if U ∈ table A d.val f then (1:ℤ) else 0).toNat := by
  have hav : Layer.avail (Z:ℝ) ∅ (R \ J.image f) := Layer.avail.sub hR sdiff_subset
  have he : R \ J.image f = (univ \ J).image f := by rw [image_sdiff _ _ f.injective,hf]
  conv_lhs => rw [← Int.toNat_natCast (count A (a * bulk (R \ J.image f))),count_cast]
  change (contribution (wt A) (a * ∏ p ∈ R \ J.image f,p)).toNat = _
  rw [hav.expand ha (Nat.cast_le.mpr hz),he,powerset_image,sum_image
    (image_injective f.injective).injOn]
  apply congrArg Int.toNat
  apply sum_congr rfl
  intro U _
  rw [Layer.coeff,← sum_attach]
  simp [table,wt,bulk]

theorem encoded (A : Set ℕ) {R : Finset ℕ} (hR : primes Z R) (ha : 0 < a) (hz : a ≤ Z)
    (hh : R.card = h) (hp : ∀ i, p i ⊆ R) :
    (fun i => count A (a * bulk (R \ p i))) ∈ (codes p A a h Z).image (decode p a h) := by
  let f := R.orderEmbOfFin hh
  let e : ↥(labels p) → Fin h := fun x => (R.orderIsoOfFin hh).symm ⟨x.val,labels_in hp x.property⟩
  have he (x) : f (e x) = x.val := by
    unfold f e
    rw [← coe_orderIsoOfFin_apply,OrderIso.apply_symm_apply]
  have hj (i : ι) : (positions p e i).image f = p i := by
    ext u
    simp only [positions,image_image,Function.comp_def,he,mem_image,mem_filter,mem_attach,true_and]
    constructor
    · rintro ⟨x,hx,rfl⟩; exact hx
    · intro hu
      exact ⟨⟨u,mem_biUnion.mpr ⟨i,mem_univ _,hu⟩⟩,hu,rfl⟩
  have ht : tuple Z f := by
    intro x
    obtain ⟨hx,hx',_⟩ := hR (f x) (orderEmbOfFin_mem _ _ _)
    exact ⟨hx,Nat.cast_lt.mp hx'⟩
  refine mem_image.mpr ⟨(e,fun d => table A d.val f), mem_product.mpr
    ⟨mem_univ _,Fintype.mem_piFinset.mpr fun d => mem_filter.mpr ⟨mem_univ _,f,ht,rfl⟩⟩,?_⟩
  funext i
  exact ((equation A hR ha hz f (image_orderEmbOfFin_univ _ _) (positions p e i)).symm.trans
    (by rw [hj]))

end Words

end Patterns
