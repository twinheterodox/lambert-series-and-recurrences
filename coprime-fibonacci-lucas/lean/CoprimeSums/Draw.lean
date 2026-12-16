module

public import CoprimeSums.Positions

@[expose] public section
noncomputable section
namespace CoprimeSums
open Finset

open Sieve
namespace World

variable (w : World)
def unfrozen := {n ∈ w.S | w.X < n}

structure Draw (N : ℕ) : Prop where
  pos : 0 < N
  avoid : ∀ i ∈ w.G, ∀ j ∈ Icc 1 w.H, ¬ i ∣ N + j
  total : ∑ j ∈ Icc 1 w.H, #(divs w.rest (N+j)) ≤ 2310*w.H*(w.m+1)
  ends : ∀ i ∈ w.labels, ∀ j : ℕ, #(divs w.unfrozen (w.point N i j)) ≤
    5000*w.H^2*(j+1)^5

theorem interior {b t : ℕ} (hb : b < 2*w.Z^2)
    (ht : t ∈ pool w.H w.Q b w.Z w.E w.G) (j : ℕ) (hj : j ∈ Icc 1 w.H) :
    #(divs w.rest (b+w.Q*t+j)) ≤ hits w.F (b+w.Q*t+j) + 5 := by
  let N := b+w.Q*t
  have hp : 0 < N+j := Nat.add_pos_right _ (mem_Icc.mp hj).1
  have hq : t < w.Z^2 := mem_range.mp (mem_filter.mp ht).1
  have hu : N+j ≤ w.Z^5 := (Nat.add_le_add_left (mem_Icc.mp hj).2 _).trans
    ((Nat.le_add_right _ w.Z).trans (w.range_bound hb hq))
  have hh := large_divs (w.cop.mono (show w.rest ⊆ w.S from fun _ h => h.1)) w.sizes.1 hp hu
  let A := divs w.rest (N+j)
  have hs : A ⊆ w.F.filter (fun n => n ∣ N+j) ∪ A.filter (fun n => w.Z < n) := by
    intro n hn
    by_cases hz : w.Z < n
    · exact mem_union_right _ (mem_filter.mpr ⟨hn,hz⟩)
    obtain ⟨hm,hd⟩ := (mem_divs hp).mp hn
    rcases mem_union.mp (w.mem_EF.mpr ⟨hm,le_of_not_gt hz⟩) with he|hf
    · exact (avoids ht (mem_union_left _ he) (Nat.zero_lt_of_lt hm.2.1) hj hd).elim
    exact mem_union_left _ (mem_filter.mpr ⟨hf,hd⟩)
  exact (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left hh _))

theorem endpoint {b t : ℕ} (hb : w.Z^2 ≤ b) (hu : b < 2*w.Z^2)
    (ht : t < w.Z^2) {i : Label} (hi : i ∈ w.labels) (hd : i.1 ∣ b)
    (j : ℕ) (he : j < w.Z → hits (w.E ∪ w.F) (w.offset b i j + w.Q*t) ≤
      2304*w.H^2*(j+1)*(j+2)) :
    #(divs w.unfrozen (w.point (b+w.Q*t) i j)) ≤ 5000*w.H^2*(j+1)^5 := by
  let N := b+w.Q*t
  let x := w.point N i j
  have hp := w.point_le N j i
  have ha : N+w.H+w.Z ≤ w.Z^5 := w.range_bound hu ht
  have hh := w.hh
  have hh' : 1 ≤ w.H^2 := Nat.one_le_pow _ _ hh
  have hj5 : 1 ≤ (j+1)^5 := by exact Nat.one_le_pow _ _ (by omega)
  by_cases hj : j < w.Z
  · have hx : 0 < x := w.point_pos hi (hb.trans (Nat.le_add_right _ _)) hj
    have hxl : x ≤ w.Z^5 := hp.trans ((Nat.add_le_add_left hj.le _).trans ha)
    let A := divs w.unfrozen x
    have hs : A ⊆ (w.E ∪ w.F).filter (fun n => n ∣ w.offset b i j + w.Q*t) ∪ w.G ∪
        A.filter (fun n => w.Z < n) := by
      intro n hn
      by_cases hz : w.Z < n
      · exact mem_union_right _ (mem_filter.mpr ⟨hn,hz⟩)
      obtain ⟨⟨hm,hl⟩,hdv⟩ := (mem_divs hx).mp hn
      apply mem_union_left
      by_cases hc : n.Coprime w.D.factorial
      · apply mem_union_left
        refine mem_filter.mpr ⟨w.mem_EF.mpr ⟨⟨hm,hl,hc⟩,le_of_not_gt hz⟩,?_⟩
        rw [w.offset_eq hi hb hd hj]
        exact dvd_mul_of_dvd_right hdv _
      exact mem_union_right _ (w.mem_G.mpr ⟨hm,hl,hc⟩)
    have hg := large_divs (w.cop.mono (show w.unfrozen ⊆ w.S from fun _ h => h.1)) w.sizes.1 hx hxl
    refine (card_le_card hs).trans ((card_union_le _ _).trans
      ((Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add (he hj) w.bands.count)) hg).trans ?_))
    have hm : (j+1)*(j+2) ≤ 2*(j+1)^5 := by
      have hk := Nat.pow_le_pow_right (show 0 < j+1 by omega) (by decide : 2 ≤ 5)
      nlinarith
    have hz : w.H ≤ w.H^2 := Nat.le_self_pow (by decide) _
    nlinarith [Nat.mul_le_mul_left (w.H^2) hm,Nat.mul_le_mul_left (w.H^2) hj5]
  · have hs := Nat.pow_le_pow_left (show w.Z ≤ j+1 by omega) 5
    have he' : j+1 ≤ (j+1)^5 := Nat.le_self_pow (by decide) _
    refine (divs_le _ _).trans (hp.trans ?_)
    have hs' : (j+1)^5 ≤ w.H^2*(j+1)^5 := Nat.le_mul_of_pos_left _ hh'
    rw [mul_assoc]
    omega

theorem draw (r : ℕ) (hr : w.D.factorial ∣ r) :
    ∃ N, N ≡ r [MOD w.Q] ∧ w.Draw N := by
  let b := w.Z^2 + (r + (w.Q-1) * w.Z^2) % w.Q
  have hq := w.qpos
  have hz := w.sizes.1
  have hb : w.Z^2 ≤ b := Nat.le_add_right _ _
  have hu : b < 2*w.Z^2 := by
    have h1 := Nat.mod_lt (r + (w.Q-1) * w.Z^2) hq
    have h2 := w.qle
    have h3 : w.Z ≤ w.Z^2 := Nat.le_self_pow (by decide) _
    unfold b
    omega
  have hcong : b ≡ r [MOD w.Q] := by
    change (w.Z^2 + (r + (w.Q-1)*w.Z^2) % w.Q) % w.Q = r % w.Q
    rw [Nat.add_mod_mod,add_left_comm,← one_add_mul, show 1+(w.Q-1)=w.Q by omega,Nat.add_mul_mod_self_left]
  have hd (i : Label) (hi : i ∈ w.labels) : i.1 ∣ b :=
    (hcong.dvd_iff (w.label_dvd hi)).mpr ((Nat.dvd_factorial (w.mem_labels.mp hi).1
      (w.mem_labels.mp hi).2).trans hr)
  obtain ⟨t,ht,hf,he⟩ := w.bands.choose b w.labels w.label_num (w.offset b)
  have ht' : t < w.Z^2 := mem_range.mp (mem_filter.mp ht).1
  refine ⟨b+w.Q*t, ?_, Nat.add_pos_left (lt_of_lt_of_le (by positivity) hb) _, ?_, ?_, ?_⟩
  · exact (show b+w.Q*t ≡ b [MOD w.Q] from Nat.add_mul_mod_self_left _ _ _).trans hcong
  · intro i hi j hj
    exact avoids ht (mem_union_right _ hi) (Nat.zero_lt_of_lt (w.mem_G.mp hi).2.1) hj
  · refine (sum_le_sum (w.interior hu ht)).trans ?_
    rw [sum_add_distrib,sum_const,smul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel]
    nlinarith
  · exact fun i hi j => w.endpoint hb hu ht' hi (hd i hi) j (he i hi j)

end World
end CoprimeSums
