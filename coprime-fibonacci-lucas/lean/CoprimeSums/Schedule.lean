module

public import CoprimeSums.Draw

@[expose] public section
noncomputable section
namespace CoprimeSums
open Finset

open scoped Classical

namespace World
variable (w : World)

def large := w.T.filter fun n => 10*w.H^3 < n ∧ n.Coprime w.D.factorial
def fixedSet := w.T \ w.large

theorem large_sub : w.large ⊆ w.T := filter_subset _ _

theorem fixed_num : #w.fixedSet ≤ 11*w.H^3 := by
  let g := (exceptional_finite w.cop w.D).toFinset
  have hg : #g ≤ w.D := exceptional_card w.cop w.D g fun _ hi => (Set.Finite.mem_toFinset _).mp hi
  have ht : w.fixedSet ⊆ Icc 1 (10*w.H^3) ∪ g := by
    intro n hn
    obtain ⟨hm,hx⟩ := mem_sdiff.mp hn
    have hs := ((w.init n).mp hm).1
    by_cases hc : n.Coprime w.D.factorial
    · exact mem_union_left _ (mem_Icc.mpr ⟨(w.pos n hs).le, le_of_not_gt
        (fun h => hx (mem_filter.mpr ⟨hm,h,hc⟩))⟩)
    exact mem_union_right _ ((Set.Finite.mem_toFinset _).mpr ⟨hs,hc⟩)
  refine (card_le_card ht).trans ((card_union_le _ _).trans ?_)
  rw [Nat.card_Icc,Nat.add_sub_cancel]
  have := w.hd
  have : w.H ≤ w.H^3 := Nat.le_self_pow (by decide) _
  omega

def base := w.D.factorial^2 * ∏ n ∈ w.fixedSet, n

theorem factor : w.Q = w.base * ∏ n ∈ w.large, n := by
  rw [Q,base,mul_assoc, fixedSet,prod_sdiff w.large_sub]

theorem cop_large {n : ℕ} (hn : n ∈ w.large) : n.Coprime w.base := by
  have hs := ((w.init n).mp (w.large_sub hn)).1
  refine ((mem_filter.mp hn).2.2.pow_right 2).mul_right (Nat.Coprime.prod_right ?_)
  intro m hm
  exact w.cop hs ((w.init m).mp (mem_sdiff.mp hm).1).1
    (by rintro rfl; exact (mem_sdiff.mp hm).2 hn)

structure Scheduled (tag : ℕ → ℕ) (N : ℕ)  : Prop extends Draw w N where
  aligned : w.base ∣ N
  placed : ∀ n ∈ w.large, n ∣ N + tag n
  lim : ∀ n ∈ w.large, tag n ≤ 4*w.H^3

theorem schedule (tag : ℕ → ℕ) (ht : ∀ n ∈ w.large, tag n ≤ 4*w.H^3) :
    ∃ N, w.Scheduled tag N := by
  let x := Nat.chineseRemainderOfFinset (fun n => n - tag n) (fun n => n) w.large
    (fun n hn => (Nat.zero_lt_of_lt (mem_filter.mp hn).2.1).ne')
    (fun i hi j hj ne => w.cop ((w.init i).mp (w.large_sub hi)).1
      ((w.init j).mp (w.large_sub hj)).1 ne)
  have hc : w.base.Coprime (∏ n ∈ w.large, n) :=
    Nat.Coprime.prod_right fun _ hn => (w.cop_large hn).symm
  let y := Nat.chineseRemainder hc 0 x.val
  have ha := Nat.modEq_zero_iff_dvd.mp y.property.1
  have hd : w.D.factorial ∣ y.val := dvd_trans
    (dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)) _) ha
  obtain ⟨N,hN,hD⟩ := w.draw y.val hd
  rw [w.factor] at hN
  obtain ⟨hl,hr⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hc).mpr hN
  refine ⟨N,hD,(hl.dvd_iff dvd_rfl).mpr ha,?_,ht⟩
  intro n hn
  have he := ((hr.trans y.property.2).of_dvd
    (dvd_prod_of_mem (fun i => i) hn)).trans (x.property n hn)
  have hw := ht n hn
  have hb : 10*w.H^3 < n := (mem_filter.mp hn).2.1
  have hz := he.add_right (tag n)
  simp only [Nat.sub_add_cancel (show tag n ≤ n by omega)] at hz
  exact (hz.dvd_iff dvd_rfl).mpr dvd_rfl

variable {w} {tag : ℕ → ℕ} {N d : ℕ} (h : w.Scheduled tag N)
include h

theorem Scheduled.divides (hd : d ∈ Icc 1 w.D) : d ∣ N := by
  have hp := Nat.dvd_factorial (mem_Icc.mp hd).1 (mem_Icc.mp hd).2
  exact (dvd_mul_of_dvd_left (dvd_pow hp (by decide : (2:ℕ) ≠ 0)) _).trans h.aligned

theorem Scheduled.period (hd : d ∈ Icc 1 w.D) {q : ℕ} (hq : q ∈ Icc 1 w.D) :
    q ∣ N/d := by
  have hi := Nat.dvd_factorial (mem_Icc.mp hd).1 (mem_Icc.mp hd).2
  have hj := Nat.dvd_factorial (mem_Icc.mp hq).1 (mem_Icc.mp hq).2
  rw [Nat.dvd_div_iff_mul_dvd (h.divides hd)]
  have he := h.aligned
  rw [base,sq] at he
  exact (dvd_mul_of_dvd_left (Nat.mul_dvd_mul hi hj) _).trans he

theorem Scheduled.fixed (hd : d ∈ Icc 1 w.D) {n : ℕ} (hn : n ∈ w.fixedSet) (j : ℕ) :
    n ∣ N/d+j ↔ n ∣ j := by
  have hi := Nat.dvd_factorial (mem_Icc.mp hd).1 (mem_Icc.mp hd).2
  apply Nat.dvd_add_right
  rw [Nat.dvd_div_iff_mul_dvd (h.divides hd)]
  exact (Nat.mul_dvd_mul (dvd_pow hi (by decide : (2:ℕ) ≠ 0))
    (dvd_prod_of_mem (fun i => i) hn)).trans h.aligned

theorem Scheduled.mark (hd : d ∈ Icc 1 w.D) {n : ℕ} (hn : n ∈ w.large)
    {j : ℕ} (hj : d*j ≤ w.H) : n ∣ N/d+j ↔ tag n = d*j := by
  have hdv := (mem_filter.mp hn).2.2.of_dvd_right
    (Nat.dvd_factorial (mem_Icc.mp hd).1 (mem_Icc.mp hd).2)
  have h0 : d*(N/d+j) = N+d*j := by rw [mul_add,Nat.mul_div_cancel' (h.divides hd)]
  have hn' : 10*w.H^3 < n := (mem_filter.mp hn).2.1
  constructor
  · intro hm
    have h1 := dvd_mul_of_dvd_right hm d
    rw [h0] at h1
    have he := Nat.ModEq.add_left_cancel (Nat.ModEq.refl N)
      ((Nat.modEq_zero_iff_dvd.mpr (h.placed n hn)).trans (Nat.modEq_zero_iff_dvd.mpr h1).symm)
    have := h.lim n hn
    have : w.H ≤ w.H^3 := Nat.le_self_pow (by decide) _
    exact he.eq_of_lt_of_lt (by omega) (by omega)
  intro he
  apply hdv.dvd_of_dvd_mul_left
  rw [h0,← he]
  exact h.placed n hn

theorem Scheduled.other (hd : d ∈ Icc 1 w.D) {n : ℕ} (hn : n ∈ w.unfrozen)
    {j : ℕ} (hj : d*j ∈ Icc 1 w.H) :
    n ∣ N/d+j ↔ n ∈ w.rest ∧ n ∣ N+d*j := by
  have he : d*(N/d+j) = N+d*j := by rw [mul_add,Nat.mul_div_cancel' (h.divides hd)]
  constructor
  · intro hx
    have h1 := dvd_mul_of_dvd_right hx d
    rw [he] at h1
    exact ⟨⟨hn.1,hn.2,by by_contra hc; exact h.avoid n (w.mem_G.mpr ⟨hn.1,hn.2,hc⟩) _ hj h1⟩,h1⟩
  rintro ⟨hc,hv⟩
  rw [← he] at hv
  exact (hc.2.2.of_dvd_right (Nat.dvd_factorial (mem_Icc.mp hd).1
    (mem_Icc.mp hd).2)).dvd_of_dvd_mul_left hv

end World
end CoprimeSums
