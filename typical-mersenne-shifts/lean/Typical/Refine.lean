module
public import Typical.Stage

@[expose] public section

noncomputable section
namespace Typical
open Filter Topology Finset

open Metric

lemma next_stage {D S : Set ℝ} {d : ℝ} (hd : 0 < d) (hu : d < 1/2)
    (p : Stage D d) (hs : holes S) : ∃ q, refines S p q := by
  obtain ⟨k,hk,hk',H⟩ := hs
  obtain ⟨h,hh,hm,hb⟩ := small_step p.pos hk hu
  have hr := p.pos
  have hr' := p.small
  have hh' : h ≤ 1 := by linarith
  choose z hz hz' using fun t => H t h hh hh'
  let s := k*h^2/2
  have hs0 : 0 < s := by unfold s; positivity
  have hs1 : s ≤ h := by
    unfold s
    nlinarith [mul_le_mul_of_nonneg_right hk' (sq_nonneg h)]
  let f := fun x => z (p.f x + grid h (offset p x))
  have near (x a : ℝ) (ha : a ∈ closedBall (f x) s) :
      |a-(p.f x + grid h (offset p x))| ≤ 2*h := by
    rw [mem_closedBall,Real.dist_eq] at ha
    exact (abs_sub_le _ (f x) _).trans
      ((add_le_add (ha.trans hs1) (hz _)).trans (by linarith))
  have nest (x : ℝ) (hx : x ∈ D) : closedBall (f x) s ⊆ box p x ∩ Sᶜ := by
    intro a ha
    constructor
    · have hv := abs_le.mp (offset_bound p hd x hx)
      obtain ⟨hl,hu'⟩ := grid_error hh (offset p x)
      have hb' := abs_le.mp (near x a ha)
      rw [box,mem_closedBall,Real.dist_eq,abs_le]
      constructor <;> linarith
    · intro he
      rw [mem_closedBall,Real.dist_eq] at ha
      have ha' : k*h^2 ≤ |a-f x| := hz' _ a he
      unfold s at ha hs0
      linarith
  refine ⟨⟨f,s,hs0,hs1.trans hh',?_⟩,by change s ≤ p.r/2; linarith,nest⟩
  intro x hx y hy
  rcases p.control x hx y hy with ⟨he,hxy⟩|hxy
  · rcases spacing hd hu hr hh hb hxy (offset_eq p he) with ⟨hg,hl⟩|hl
    · exact Or.inl ⟨by unfold f; rw [he,hg],hl⟩
    · right
      intro a ha b hb'
      have hnear := near y b hb'
      rw [← he] at hnear
      exact hl a b _ (near x a ha) hnear
  · exact Or.inr fun a ha b hb' => hxy a (nest x hx ha).1 b (nest y hy hb').1

end Typical
