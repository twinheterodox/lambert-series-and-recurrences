module
public import Typical.Visits

@[expose] public section

noncomputable section
namespace Typical
open Filter Topology Finset

def moving (g : ℝ → ℝ) (S : Set ℝ) (c : ℝ) :=
  ∀ x ∈ S, ∀ y ∈ S, c * |x-y| ≤ |g x - g y|

lemma visit_dist {x y a b : ℝ} {m n : ℕ} {l : Label}
    (hx : x ∈ shifts) (hy : y ∈ shifts) (hm : 4 ≤ m) (hn : 4 ≤ n)
    (ha : visit x a m l) (hb : visit y b n l) :
    |(a-b) - (x*u m-y*u n) * sec (x*u m) (y*u n) (code l)| ≤
      2 * max (u m) (u n) * u l.1 ^ 2 := by
  rw [← sec_eq (by norm_num) (short_shift hx hm) (short_shift hy hn)]
  have h := visit_bound hx hm ha
  have k := visit_bound hy hn hb
  have p := mul_le_mul_of_nonneg_right (le_max_left (u m) (u n)) (sq_nonneg (u l.1))
  have q := mul_le_mul_of_nonneg_right (le_max_right (u m) (u n)) (sq_nonneg (u l.1))
  exact abs_le.mpr ⟨by linarith only [p,h.2,k.1],by linarith only [q,k.2,h.1]⟩

lemma moving_thin {c : ℝ} {g : ℝ → ℝ} {S : Set ℝ} (hc : 0 < c)
    (hg : moving g S c) : thin {t ∈ S | often t (g t)} := by
  let P (m : ℕ) := 4 ≤ m ∧ u m ≤ c/2
  have hP : ∀ᶠ m in atTop, P m := (eventually_ge_atTop 4).and
    (u_tends.eventually (ge_mem_nhds (by linarith : 0 < c/2)))
  let E (i : Index) := {t ∈ S | t ∈ shifts ∧ P i.1 ∧ visit t (g t) i.1 i.2}
  apply cover_thin E (by positivity : 0 ≤ 4/c)
  · rintro t ⟨ht,h⟩ bad
    have q : {i | ¬ t ∈ E i}ᶜ.Finite := bad
    obtain ⟨l,⟨m,hm,hv⟩,hl⟩ := ((cover_visits h P hP).and_eventually
      (show ∀ᶠ l in cofinite, l ∉ Prod.snd '' {i | ¬ t ∈ E i}ᶜ by
        exact eventually_cofinite.mpr (by simp only [not_not,Set.ofPred_mem_eq]; exact q.image Prod.snd))).exists
    exact hl ⟨(m,l),fun hn => hn ⟨ht,h.1,hm,hv⟩,rfl⟩
  rintro ⟨m,l⟩ x ⟨hxs,hx,⟨hm,hu⟩,ha⟩ y ⟨hys,hy,_,hb⟩
  have a := visit_dist hx hy hm hm ha hb
  rw [max_self,← sub_mul] at a
  have k := (sec_est (by norm_num) (short_shift hx hm) (short_shift hy hm) (code l)).2.2
  have hp : 0 ≤ sec (x*u m) (y*u m) (code l) := by
    apply tsum_nonneg
    intro i
    unfold pick
    split
    · exact mul_nonneg (wp (small hx m).2 _).le (wp (small hy m).2 _).le
    · exact le_rfl
  have r := abs_sub_abs_le_abs_sub (g x - g y)
    ((x-y)*u m * sec (x*u m) (y*u m) (code l))
  rw [abs_mul,abs_mul,abs_of_nonneg hp,abs_of_pos (up m)] at r
  have h := mul_le_mul_of_nonneg_left (show u m * sec (x*u m) (y*u m) (code l) ≤ c/2 from
    (mul_le_of_le_one_right (up _).le (by linarith)).trans hu) (abs_nonneg (x-y))
  change _ ≤ 4/c * (u m * u l.1 ^ 2)
  rw [div_mul_eq_mul_div,le_div_iff₀ hc]
  linarith only [r,a,h,hg x hxs y hys]

end Typical
