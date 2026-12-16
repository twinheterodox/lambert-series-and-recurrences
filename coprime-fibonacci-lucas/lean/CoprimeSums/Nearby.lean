module

public import CoprimeSums.Schedule

@[expose] public section
noncomputable section
namespace CoprimeSums
open Finset

open scoped Classical
namespace World

variable {w : World} {N R B : ℕ} {tag : ℕ → ℕ}

def pattern (i : Label) (j : ℕ) : ℕ :=
  if i.2.2 then i.1*j else 0

def back (i : Label) (j : ℕ) : ℕ :=
  if i.2.2 then 0 else i.1*j

def aim (w : World) (i : Label) (j : ℕ) :=
  i.1 * w.shift i + pattern i j - back i j

theorem Scheduled.at_point (h : w.Scheduled tag N) {i : Label} (hi : i ∈ w.labels)
    {n j : ℕ} (hn : n ∈ w.large) (hd : n ∈ divs w.S (w.point N i j)) (hj : j ≤ w.H^2) :
    tag n + back i j = i.1 * w.shift i + pattern i j := by
  have hdiv := h.divides (mem_Icc.mpr (w.mem_labels.mp hi))
  have hp : 0 < w.point N i j := by
    obtain ⟨hm,_⟩ := mem_filter.mp hd
    exact (mem_Icc.mp hm).1.trans (mem_Icc.mp hm).2
  have hb : i.1 * w.point N i j + back i j = N + (i.1 * w.shift i + pattern i j) := by
    simp only [point, back, pattern] at hp ⊢
    split_ifs at hp ⊢
    · rw [Nat.mul_add, Nat.mul_add,Nat.mul_div_cancel' hdiv]
      omega
    · have hs : j ≤ N/i.1 + w.shift i := by omega
      rw [← Nat.mul_add, Nat.sub_add_cancel hs, Nat.mul_add, Nat.mul_div_cancel' hdiv,add_zero]
  have hdv := dvd_mul_of_dvd_right ((mem_divs hp).mp hd).2 i.1
  have hc : tag n + back i j ≡ i.1 * w.shift i + pattern i j [MOD n] := by
    apply Nat.ModEq.add_left_cancel (Nat.ModEq.refl N)
    rw [← add_assoc,← hb]
    exact ((Nat.modEq_zero_iff_dvd.mpr (h.placed n hn)).trans
      (Nat.modEq_zero_iff_dvd.mpr hdv).symm).add_right _
  have h1 : i.1*j ≤ w.H^3 := by
    rw [show (3:ℕ) = 2+1 by decide,pow_succ']
    exact Nat.mul_le_mul ((w.mem_labels.mp hi).2.trans w.hd) hj
  have h2 : i.1 * w.shift i ≤ w.H := by
    simp only [shift]
    split
    · exact Nat.mul_div_le _ _
    · simp
  have h3 : w.H ≤ w.H^3 := Nat.le_self_pow (by decide) _
  have h4 := h.lim n hn
  have h5 : 10*w.H^3 < n := (mem_filter.mp hn).2.1
  apply hc.eq_of_lt_of_lt <;> simp only [back,pattern] <;> split <;> omega

def spaced (w : World) (L B R : ℕ) (tag : ℕ → ℕ) : Prop :=
  ∀ p < 4*w.H^3, (∃ n ∈ w.large, tag n = p) →
    w.H ≤ B*p ∧ 2*p ≤ w.H ∧
    ∀ d ∈ Icc 1 w.D, d.Coprime L → d ∣ p →
      #(w.large.filter fun n => tag n = p) ≤ 2^(w.H/(B*R*d))

theorem distance {i : Label} (hi : i ∈ w.labels) {p j : ℕ} (hb : 2 ≤ B)
    (he : p + back i j = i.1*w.shift i + pattern i j)
    (hp : w.H ≤ B*p) (hu : 2*p ≤ w.H) :
    i.1 ∣ p ∧ w.H ≤ B * i.1 * (j+1) := by
  have hc : i.1 ∣ p := by
    have h0 : i.1 ∣ p + back i j := by
      rw [he]
      exact dvd_add (dvd_mul_right _ _) (by unfold pattern; split <;> simp)
    exact (Nat.dvd_add_left (show i.1 ∣ back i j by unfold back; split <;> simp)).mp h0
  refine ⟨hc,?_⟩
  have hd := (w.mem_labels.mp hi).1
  simp only [back,pattern,shift] at he
  have hl := Nat.lt_mul_div_succ w.H hd
  split_ifs at he <;> nlinarith [Nat.mul_le_mul_left B (show 0 ≤ i.1*j by omega),
    Nat.mul_le_mul_right (i.1*(j+1)) hb]

theorem near_limit {L : ℕ} (h : w.Scheduled tag N) (hs : w.spaced L B R tag)
    (hb : 2 ≤ B) (hr : 0 < R) (hh : R ≤ w.H)
    {i : Label} (hi : i ∈ w.labels) (hc : i.1.Coprime L) (j : ℕ) :
    #(w.large ∩ divs w.S (w.point N i j)) ≤ 2^((j+1)/R) := by
  by_cases hj : j ≤ w.H^2
  · by_cases ht : (w.large ∩ divs w.S (w.point N i j)).Nonempty
    · obtain ⟨n,hn⟩ := ht
      obtain ⟨hl,hd⟩ := mem_inter.mp hn
      have he := h.at_point hi hl hd hj
      have h0 : tag n < 4*w.H^3 := by
        have h1 : i.1*j ≤ w.H^3 := by
          rw [show (3:ℕ) = 2+1 by decide,pow_succ']
          exact Nat.mul_le_mul ((w.mem_labels.mp hi).2.trans w.hd) hj
        have h2 : i.1 * w.shift i ≤ w.H := by
          simp only [shift]
          split
          · exact Nat.mul_div_le _ _
          · simp
        have h3 : w.H ≤ w.H^3 := Nat.le_self_pow (by decide) _
        have := w.hh
        simp only [pattern,back] at he
        split at he <;> omega
      obtain ⟨h1,h2,h3⟩ := hs _ h0 ⟨n,hl,rfl⟩
      obtain ⟨hdv,hdist⟩ := distance hi hb he h1 h2
      have sub : w.large ∩ divs w.S (w.point N i j) ⊆
          w.large.filter (fun m => tag m = tag n) := by
        intro m hm
        obtain ⟨ha,hb'⟩ := mem_inter.mp hm
        exact mem_filter.mpr ⟨ha, Nat.add_right_cancel ((h.at_point hi ha hb' hj).trans he.symm)⟩
      refine (card_le_card sub).trans ((h3 _ (mem_Icc.mpr (w.mem_labels.mp hi)) hc hdv).trans ?_)
      apply Nat.pow_le_pow_right (by decide)
      rw [Nat.le_div_iff_mul_le hr]
      have hp := (w.mem_labels.mp hi).1
      apply Nat.le_of_mul_le_mul_left _ (show 0 < B*i.1 by positivity)
      calc
        _ = B*R*i.1*(w.H/(B*R*i.1)) := by ring
        _ ≤ w.H := Nat.mul_div_le _ _
        _ ≤ _ := hdist
    rw [not_nonempty_iff_eq_empty.mp ht,card_empty]
    exact Nat.zero_le _
  · refine (card_le_card (inter_subset_left.trans w.large_sub)).trans ?_
    rw [w.size]
    exact Nat.pow_le_pow_right (by decide) ((Nat.le_div_iff_mul_le hr).mpr
      ((Nat.mul_le_mul_left _ hh).trans (by rw [← sq]; omega)))

theorem local_count {L : ℕ} (h : w.Scheduled tag N) (hs : w.spaced L B R tag)
    (hb : 2 ≤ B) (hr : 0 < R) (hh : R ≤ w.H)
    {i : Label} (hi : i ∈ w.labels) (hc : i.1.Coprime L) (j : ℕ) :
    #(divs w.S (w.point N i j)) ≤
      5011*w.H^3*(j+1)^5 + 2^((j+1)/R) := by
  let x := w.point N i j
  have sub : divs w.S x ⊆ (w.fixedSet ∪ divs w.unfrozen x) ∪
      (w.large ∩ divs w.S x) := by
    intro n hn
    by_cases hl : n ∈ w.large
    · exact mem_union_right _ (mem_inter.mpr ⟨hl,hn⟩)
    apply mem_union_left
    by_cases ht : n ∈ w.T
    · exact mem_union_left _ (mem_sdiff.mpr ⟨ht,hl⟩)
    obtain ⟨ha,ha',hd⟩ := mem_filter.mp hn
    have hX : w.X < n := lt_of_not_ge (fun he => ht ((w.init n).mpr ⟨ha',he⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨ha,⟨ha',hX⟩,hd⟩)
  refine (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add ((card_union_le _ _).trans
      ((Nat.add_le_add w.fixed_num (h.ends i hi j)).trans ?_)) (near_limit h hs hb hr hh hi hc j)))
  have hu : w.H^2 ≤ w.H^3 := Nat.pow_le_pow_right w.hh (by decide)
  have hz : 1 ≤ (j+1)^5 := Nat.one_le_pow _ _ (by omega)
  linarith only [Nat.mul_le_mul_left (w.H^3) hz,Nat.mul_le_mul_right ((j+1)^5) hu]

end World
end CoprimeSums
