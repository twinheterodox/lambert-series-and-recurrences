module
public import Subsum.Masks

@[expose] public section

noncomputable section
namespace Subsum
open Finset

open scoped symmDiff Classical
variable {D m L N J n H h : ℕ} {S : Finset ℕ} {Ω : Finset (Finset ℕ)}
  {F : ℕ → ℝ} {s : ℕ → Bool}

def suspects (Ω : Finset (Finset ℕ)) (f : Finset ℕ → ℕ → ℝ) (m N L : ℕ) (S : Finset ℕ) :=
  Ω.filter fun A => ∀ y ∈ S, Bad m N L y L (f A)

theorem joint (hp : 1 ≤ h) (hl : L = 120*h) (hn : N ≤ 2^h) (hm : 5*L ≤ m)
    (hn' : m < n) (hn'' : 2*n ≤ N) (hf : Free Ω (Ioc m D)) (hk : Pack D m L N J n H S) :
    (#(suspects Ω (observe D L F s) m N L S):ℝ) ≤ (#Ω:ℝ)*u (12*h*H) := by
  rw [← hk.card]
  let f := observe D L F s
  have hg := hk.good
  have hd := hk.apart
  clear hk
  induction S using Finset.induction_on with
  | empty => simp [suspects,u]
  | @insert y S hy ih =>
    have hu := hg y (mem_insert_self ..)
    have hm' := hn'.trans hu.low
    have hn₁ := hu.high
    have hn₂ : y ≤ N := by omega
    have hi := ih (fun z hz => hg z (mem_insert_of_mem hz))
      (fun _ ha _ hb => hd (mem_insert_of_mem ha) (mem_insert_of_mem hb))
    let U := suspects Ω f m N L S
    have free : Free U (readSet D m L N y) := by
      intro A ha b hb
      obtain ⟨ha,hb'⟩ := mem_filter.mp ha
      refine mem_filter.mpr ⟨hf A ha b (Subset.trans hb ?_),?_⟩
      · intro i hi'
        obtain ⟨v,hv,h⟩ := mem_biUnion.mp hi'
        have := hu.inner hv
        have := mem_Ico.mp h
        exact mem_Ioc.mpr (by omega)
      intro z hz
      have hz' := hg z (mem_insert_of_mem hz)
      have hh := hz'.high
      have hs := hd (mem_insert_self y S) (mem_insert_of_mem hz) (by rintro rfl; contradiction)
      refine (hb' z hz).transport fun i hr => Eq.symm (unchanged ?_)
      exact Disjoint.mono hb (subset_biUnion_of_mem _ (site_mem
        (hn'.trans hz'.low) (by omega) hr)) hs
    have hb := small_test hp hl hn (mask_clean (F:=F) (s:=s) hu hm' hn₂ free) hm' hm hn₂
    have eq : suspects Ω f m N L (insert y S) =
        U.filter (fun A => Bad m N L y L (f A)) := by
      ext A
      simp [suspects,U,and_left_comm,and_comm]
    change (#(suspects Ω f m N L (insert y S)):ℝ) ≤ _
    rw [eq,card_insert_of_notMem hy,Nat.mul_succ,uadd,← mul_assoc]
    exact hb.trans (mul_le_mul_of_nonneg_right hi (up _).le)

end Subsum
