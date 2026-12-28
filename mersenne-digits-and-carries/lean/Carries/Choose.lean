module
public import Carries.Piece

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open Pool
open scoped Classical
variable {s : Finset ℕ} {T : ℕ} {r : ℝ}

theorem select_piece (ht : 0 < T) (hr : Rot r T) (hs : Positive s) (D i : ℕ) :
    ∃ t P u g, Piece r T D i s t P u g := by
  obtain ⟨P,hp,h1,h2,h3,h4,h5⟩ := big_period ht hs D i
  have hP := (Nat.zero_le _).trans_lt h2
  have hr' := hr.mul (dvd_trans (dvd_mul_right T _) hp)
  have hy := hs.rot (dvd_trans (dvd_mul_left (span s) T) hp)
  obtain ⟨C,hc,hk⟩ := hr'.correct hy hP
  have hk' : (↑(C+1:ℕ):ℝ) ≤ 2^P := by push_cast; exact hk
  obtain ⟨_,hf⟩ := Groups.pool_exists (C+1) (δ_pos i)
  obtain ⟨a,ha,_⟩ := hf P
  let u := a.block P
  have hu (d) (hd : d ∈ u) : P ∣ d ∧ P ≤ d :=
    ⟨(a.support ha.prime hd).1,(a.support ha.prime hd).2.1⟩
  obtain ⟨g,hg,h6,h7,h8⟩ := pick (δ_pos i) (δ_pos i) (max P (u.sup id))
  let t := s ∪ u ∪ g
  have hsu : Disjoint s u := separate h1 (fun d hd => (hu d hd).2)
  have hsg : Disjoint (s ∪ u) g := by
    apply disjoint_left.mpr
    intro p h he
    rcases mem_union.mp h with e|e
    · exact ((above_sup e).trans_lt h1).not_ge ((le_max_left _ _).trans (h6 _ he).le)
    exact (h6 _ he).not_ge ((above_sup e).trans (le_max_right _ _))
  have hv : value t = value s + value (a.block P) + value g := by
    unfold t value
    rw [sum_union hsg,sum_union hsu]
  have hpg := primeSet_positive hg
  have hpt : Positive t := (hs.union (fun d hd => hP.trans_le (hu d hd).2)).union hpg
  have h9 : 21/(P:ℝ) ≤ 21*δ i := by
    have hi := (Nat.le_mul_of_pos_right _ (period_pos ht hs)).trans h4
    have hi' : (i:ℝ)+1 ≤ P := by exact_mod_cast hi
    rw [δ,← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hi'
  refine ⟨t,P,u,g,h1,h2,h3,h4,h5,hu,hg,h6,h7,by linarith,rfl,?_,?_⟩
  · intro X hx hx'
    rw [hv]
    have hi := a.bound_initial ha hP hx (hr'.sub hy) hc hk' hx'
    linarith [insert_cost hpg hx (value s+value (a.block P)) r]
  apply shrink_period (period_rot hr hpt) (period_pos ht hpt)
    (mul_pos (span_pos (show primeSet a.pool from ha.prime)) hP)
  intro X hx hd
  rw [hv]
  have hi := a.bound_period ha hP hx (hr'.sub hy) hc hk' hd
  linarith [insert_cost hpg hx (value s+value (a.block P)) r]

end Carries
