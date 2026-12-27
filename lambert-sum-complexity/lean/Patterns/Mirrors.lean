module
public import Patterns.Trim

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

namespace Prism
open E257.Box
open scoped Classical
variable {ι : Type*} [Fintype ι] {K c m j R a : ℕ} {u : ℝ} {B Λ h : ℤ} {g v : ι → ℤ}
variable {s t : StringAt ι K}

def mirror (a : ℕ) (v : ι → ℤ) (d : Digit ι) : Digit ι :=
  ((a:ℤ)+1-d.1,fun i => -2*v i - d.2 i)

def mask (a : ℕ) (v : ι → ℤ) (s : StringAt ι K) (D : Finset (Place K)) : StringAt ι K :=
  fun p => if p ∈ D then mirror a v (s p) else s p

lemma same (ha : (a:ℤ) = 2*K+2-2*j) (hh : h = j*B + dot g v)
    (s : StringAt ι K) (D : Finset (Place K)) :
    proj K m B h g (mask a v s D) = proj K m B h g s := by
  rw [proj_eq,proj_eq]
  apply sum_congr rfl
  intro p _
  unfold mask
  split
  · have he : z B g (mirror a v (s p)) = (2*(K:ℤ)+3)*B-2*h-z B g (s p) := by
      simp only [z,mirror,dot,mul_sub,sum_sub_distrib,hh,ha]
      simp_rw [show ∀ i, g i*(-2*v i) = -2*(g i*v i) by intro; ring,← mul_sum]
      ring
    rw [project,project,he]
    unfold E257.Stage.digit
    ring
  · rfl

omit [Fintype ι] in
lemma unique (ha : (a:ℤ) = 2*K+2-2*j) (v : ι → ℤ) (s : StringAt ι K) :
    Function.Injective (mask a v s) := by
  intro D E he
  ext p
  have hh := congrArg Prod.fst (congrFun he p)
  by_cases hd : p ∈ D <;> by_cases hE : p ∈ E <;>
    simp [mask,mirror,hd,hE] at hh ⊢ <;> omega

def options (c a : ℕ) (s : StringAt ι K) := active (size c) (fun p => (s p).1) a

lemma allowed (hs : s ∈ trim ι K c m R u) (hv : error v R) (hm : 2*R ≤ m)
    {D : Finset (Place K)} (hD : D ⊆ options c a s) : mask a v s D ∈ full ι K c m := by
  obtain ⟨hs,_,he⟩ := mem_filter.mp hs
  apply Fintype.mem_piFinset.mpr
  intro p
  unfold mask
  split
  next hp =>
    apply mem_product.mpr
    refine ⟨mem_Icc.mpr (mem_filter.mp (hD hp)).2,cube_iff.mpr ?_⟩
    intro i
    have := abs_le.mp (he p i)
    have := abs_le.mp (hv i)
    change |-2*v i - (s p).2 i| ≤ (m:ℤ)
    rw [abs_le]; omega
  exact Fintype.mem_piFinset.mp hs p

lemma absolute (hb : Basis g B Λ) (hgap : Gap ι K m Λ)
    (hs : s ∈ strings ι K m) (ht : t ∈ strings ι K m) (hne : s ≠ t)
    (w : Place K → ℤ) (hw : ∀ p, B ≤ |w p| ∧ |w p| ≤ 32*((K:ℤ)+1)*B) :
    ∑ p, (Q K m:ℤ)^pos p * ((z B g (s p)-z B g (t p))*w p) ≠ 0 := by
  let x p i := coeff (s p) i - coeff (t p) i
  let y p i := if 0 ≤ w p then x p i else -x p i
  have hy : ∃ p i, y p i ≠ 0 := by
    obtain ⟨p,i,hi⟩ := diff_ne hne
    refine ⟨p,i,?_⟩
    unfold y x
    split <;> simp only [ne_eq,neg_eq_zero,hi,not_false_eq_true]
  have hd : ∀ p i, |y p i| ≤ 4*((K:ℤ)+1)*(m+1) := by
    intro p i
    unfold y
    split
    · exact digits_diff hs ht p i
    rw [abs_neg]; exact digits_diff hs ht p i
  have hn := weighted hb.toSpread (Q_lb K m).1 (by
    rw [Fintype.card_option,Nat.cast_add,Nat.cast_one,count_places]
    exact hgap.1) hb.high y hy hd (fun p => |w p|) hw (Q_lb K m).2
  refine ne_of_eq_of_ne (sum_congr rfl ?_) hn
  intro p _
  rw [← eval_difference]
  by_cases hp : 0 ≤ w p
  · simp only [y,x,hp,ite_true,abs_of_nonneg hp]
  · simp only [y,x,hp,ite_false,abs_of_neg (lt_of_not_ge hp),dot,mul_neg,sum_neg_distrib]
    ring

end Prism

end Patterns
