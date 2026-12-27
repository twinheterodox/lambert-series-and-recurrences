module
public import Patterns.Mirrors

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

namespace Prism
open E257.Box
open scoped Classical
variable {ι : Type*} [Fintype ι] {K c m j R a : ℕ} {u : ℝ} {B Λ h : ℤ} {g v : ι → ℤ}
variable {s t : StringAt ι K}

lemma magnitude (hb : Basis g B Λ) (hgap : Gap ι K m Λ)
    (hs : s ∈ strings ι K m) (ht : t ∈ strings ι K m)
    (hj : j ≤ K) (hh : 8*|h-j*B| ≤ B) (p : Place K)
    (hn : 2*j + (s p).1 + (t p).1 ≠ 2*(K:ℤ)+3) :
    let w := multiplier K B h (z B g (s p)) (z B g (t p))
    B ≤ |w| ∧ |w| ≤ 32*((K:ℤ)+1)*B := by
  obtain ⟨hs1,hs2,hs3⟩ := digits hs p
  obtain ⟨ht1,ht2,ht3⟩ := digits ht p
  have hl : 0 < Λ := lt_of_le_of_lt (by positivity) hgap.1
  have h1 := hb.tiny hl _ hs3 hgap.2
  have h2 := hb.tiny hl _ ht3 hgap.2
  have hB := hb.high
  let d := 2*j+(s p).1+(t p).1-(2*(K:ℤ)+3)
  have hd : -(12*((K:ℤ)+1)) ≤ d ∧ d ≤ 12*((K:ℤ)+1) := by unfold d; omega
  have he : ∀ w : ℤ, w = multiplier K B h (z B g (s p)) (z B g (t p)) →
       2*d*B - B ≤ w ∧ w ≤ 2*d*B+B := by
    rintro w rfl
    unfold multiplier z d
    constructor <;> linarith [le_abs_self (h-j*B),neg_le_abs (h-j*B),
      le_abs_self (dot g (s p).2),neg_le_abs (dot g (s p).2),le_abs_self (dot g (t p).2),
      neg_le_abs (dot g (t p).2)]
  intro w
  have hw := he w rfl
  constructor
  · rcases (show d ≤ -1 ∨ 1 ≤ d by unfold d; omega) with h | h
    · linarith [neg_le_abs w,mul_le_mul_of_nonneg_right h hB.le]
    · linarith [le_abs_self w,mul_le_mul_of_nonneg_right h hB.le]
  · have hk := mul_nonneg (Int.natCast_nonneg K) hB.le
    exact abs_le.mpr (by constructor <;> linarith [mul_le_mul_of_nonneg_right hd.1 hB.le,
      mul_le_mul_of_nonneg_right hd.2 hB.le])

theorem recover (hb : Basis g B Λ) (hgap : Gap ι K m Λ)
    (hs : s ∈ trim ι K c m R u) (ht : t ∈ full ι K c m) (hv : error v R) (hm : 2*R ≤ m)
    (hj : j ≤ K) (hh : h = j*B + dot g v) (ha : (a:ℤ) = 2*K+2-2*j)
    (he : proj K m B h g s = proj K m B h g t) :
    ∃ D ⊆ options c a s, mask a v s D = t := by
  let D := univ.filter fun p => (s p).1+(t p).1 = (a:ℤ)+1
  have hd : D ⊆ options c a s := by
    intro p hp
    obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_product.mp (Fintype.mem_piFinset.mp ht p)).1
    have := (mem_filter.mp hp).2
    apply mem_filter.mpr
    exact ⟨mem_univ _,by dsimp only; omega⟩
  refine ⟨D,hd,?_⟩
  let y := mask a v s D
  have hy : y ∈ strings ι K m := subset (allowed hs hv hm hd)
  have hc : 8*|h-j*B| ≤ B := by
    rw [hh,add_sub_cancel_left]
    exact hb.tiny (by exact lt_of_le_of_lt (by positivity) hgap.1) v hv
      ((mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr (show R ≤ m by omega))
        (by positivity)).trans hgap.2)
  let w := fun p => multiplier K B h (z B g (y p)) (z B g (t p))
  have hw : ∀ p, B ≤ |w p| ∧ |w p| ≤ 32*((K:ℤ)+1)*B := by
    intro p
    apply magnitude hb hgap hy (subset ht) hj hc
    unfold y mask
    split
    next hp =>
      have := (mem_filter.mp hp).2
      simp only [mirror]
      omega
    next hp =>
      have hn : (s p).1+(t p).1 ≠ (a:ℤ)+1 := fun e => hp (mem_filter.mpr ⟨mem_univ _,e⟩)
      omega
  by_contra hn
  apply absolute hb hgap hy (subset ht) hn w hw
  have h1 : 2*(proj K m B h g y - proj K m B h g t) = 0 := by
    unfold y
    rw [same ha hh,he,sub_self,mul_zero]
  rw [proj_eq,proj_eq,← sum_sub_distrib,mul_sum] at h1
  refine Eq.trans ?_ h1
  apply sum_congr rfl
  intro p _
  dsimp only [w,multiplier,project,E257.Stage.digit]
  ring

end Prism

end Patterns
