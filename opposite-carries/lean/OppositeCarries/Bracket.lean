module
public import OppositeCarries.Selection

@[expose] public section

namespace OppositeCarries
open Finset Filter
open scoped Classical Topology
noncomputable section

variable {b D n k : ℕ} {a u e : Row} {x : ℝ}

def Between (b D : ℕ) (e a : Row) (n : ℕ) (x : ℝ) :=
  (∃ l, Valid D l ∧ read b l = e ∧ Before n l a ∧ value l b ≤ x) ∧
  (∃ r, Valid D r ∧ read b r = e ∧ Before n r a ∧ x ≤ value r b)

lemma next_plus (hb : 2 ≤ b) (hn : 3 ≤ n) (h : Before (n+1) u a) :
    nextDigit b e a n (a n+b) = pick b 0 (incoming b u (n+1)+1) (e (n+1)) := by
  rw [incoming_eq h,nextDigit,← add_assoc (incoming b a n),
    Nat.add_div_right _ (by omega : 0 < b),incoming,incoming,carry,split_F _ (by omega : 0 < n),
    add_assoc (a n) (proper a n),add_comm (a n),add_assoc (proper a (n+1))]

lemma next_low (hb : 2 ≤ b) (hn : 3 ≤ n) (he : Message b e)
    (hr : read b u = e) (h : Before (n+1) u a) (hd : u (n+1) < b) :
    u (n+1) = nextDigit b e a n (a n) := by
  rw [next_actual (by omega),← incoming_eq h]
  apply pick_unique hb (he.lt hb _) (by omega) (by omega)
  rw [← read_at (by omega : 0 < n+1),hr]

lemma next_high (hb : 2 ≤ b) (hn : 3 ≤ n) (he : Message b e) (hr : read b u = e)
    (h : Before (n+1) u a) (hd : b^2+1-b ≤ u (n+1)) (hd' : u (n+1) < b^2+1-b+b) :
    u (n+1) = b^2+1-b + nextDigit b e a n (a n+b) := by
  rw [next_plus hb hn h]
  let g := incoming b u (n+1)
  let c := pick b 0 (g+1) (e (n+1))
  have hc : c < b := by simpa [c] using (pick_range hb 0 (g+1) (e (n+1))).2
  have hh : b^2+1-b = (b-1)*b+1 := by
    have := Nat.sub_mul b 1 b
    rw [one_mul] at this
    rw [sq]
    have : b ≤ b*b := by nlinarith
    omega
  have h₁ : (g+u (n+1))%b=e (n+1) := (read_at (by omega : 0 < n+1)).symm.trans (congrFun hr _)
  have h₂ : (g+(b^2+1-b+c))%b=e (n+1) := by
    rw [hh, show g+((b-1)*b+1+c) = g+1+c+(b-1)*b by omega,Nat.add_mul_mod_self_right]
    exact pick_ok hb (he.lt hb _) _ _
  exact (pick_unique hb (he.lt hb _) hd hd' h₁).trans
    (pick_unique (k:=b^2+1-b) hb (he.lt hb _) (by omega) (by omega) h₂).symm

lemma bracket_low (hb : 2 ≤ b) (hD : b ≤ D+1) (hn : 3 ≤ n) (he : Message b e)
    (ha : Fits b D e (n+1) a) (hs : a n < b ∨ cost b k e a n (a n) ≤ x)
    (hx : ∃ l, Valid D l ∧ read b l = e ∧ Before n l a ∧ value l b ≤ x) :
    ∃ l, Valid D l ∧ read b l = e ∧ Before (n+1) l a ∧ value l b ≤ x := by
  obtain ⟨u,hu,hr,h,ht⟩ := extend (k:=0) hb he (by omega) ha (by omega)
  have hw := width_lt hb (by omega : 0 < n)
  unfold width at hw
  have hl := upper_tail (n:=n) (k:=b-1) hb hu fun j hj => by have := (ht j hj).2; omega
  rw [Nat.cast_sub (by omega : 1 ≤ b),Nat.cast_one,pref_congr (b:=b) (fun i hi => h i (Nat.lt_succ_of_le hi)),
    cut_step (by omega)] at hl
  rcases hs with hd|hc
  · obtain ⟨l,hl',hr',hh,hh'⟩ := hx
    have hm := mod_of_read (by omega : 0 < n) hh
      ((congrFun hr' n).trans (ha.matched n (by omega)).symm)
    rcases lt_trichotomy (l n) (a n) with hd'|hd'|hd'
    · have := separate hm hd'
      omega
    · exact ⟨l,hl',hr',hh.succ hd',hh'⟩
    · refine ⟨u,hu,hr,h,?_⟩
      have hv := (pref_error hb hl'.digits.2 n).1
      rw [cut_step (by omega),cut_congr hh (by omega)] at hv
      have hi : (a n:ℝ)+1 ≤ l n := by exact_mod_cast hd'
      linarith [mul_le_mul_of_nonneg_right hi (w_pos hb (by omega : 0 < n)).le]
  · refine ⟨u,hu,hr,h,?_⟩
    unfold cost at hc
    split at hc
    · linarith
    · have hd : u (n+1) < b := by simpa using (ht (n+1) le_rfl).2
      have hg := (upper_tail (n:=n+1) (k:=b-1) hb hu fun j _hj => by
        have := (ht j (by omega)).2; omega)
      rw [Nat.cast_sub (by omega : 1 ≤ b),Nat.cast_one,pref_step,next_low hb hn he hr h hd,
        pref_congr (b:=b) (fun i hi => h i (Nat.lt_succ_of_le hi)),cut_step (by omega)] at hg
      have hw' := width_lt hb (by omega : 0 < n+1)
      unfold width at hw'
      linarith

lemma bracket_high (hb : 2 ≤ b) (hD : b^2 ≤ D) (hk : k = 0 → b^2+b ≤ D+1)
    (hn : 3 ≤ n) (he : Message b e) (ha : Fits b D e (n+1) a)
    (hs : a n + b ≤ D → x < cost b k e a n (a n+b))
    (hx : ∃ r, Valid D r ∧ read b r = e ∧ Before n r a ∧ x ≤ value r b) :
    ∃ r, Valid D r ∧ read b r = e ∧ Before (n+1) r a ∧ x ≤ value r b := by
  have hDb : b ≤ D+1 := by nlinarith
  by_cases hc : a n + b ≤ D
  · specialize hs hc
    unfold cost at hs
    rw [Nat.cast_add] at hs
    split at hs
    · rename_i hk'
      obtain ⟨u,hu,hr,h,ht⟩ := extend (k:=D+1-b) hb he (by omega) ha (by omega)
      refine ⟨u,hu,hr,h,?_⟩
      have ht' := lower_tail (n:=n) hb hu fun i hi => (ht i hi).1
      rw [Nat.cast_sub hDb,Nat.cast_add,Nat.cast_one,pref_congr (b:=b) (fun i hi => h i (Nat.lt_succ_of_le hi)),
        cut_step (by omega)] at ht'
      linarith [spacing hb hn (hk hk')]
    · have hbb : b ≤ b^2+1 := by nlinarith
      obtain ⟨u,hu,hr,h,ht⟩ := extend (k:=b^2+1-b) hb he (by omega) ha (by omega)
      refine ⟨u,hu,hr,h,?_⟩
      have hd := next_high hb hn he hr h (ht _ le_rfl).1 (ht _ le_rfl).2
      have ht' := lower_tail (n:=n+1) hb hu fun i hi => (ht i (by omega)).1
      rw [pref_step,hd,pref_congr (b:=b) (fun i hi => h i (Nat.lt_succ_of_le hi)),cut_step (by omega),
        Nat.cast_add,Nat.cast_sub hbb,Nat.cast_add,Nat.cast_one,Nat.cast_pow] at ht'
      have hw := slack hb hn
      rw [mass_step hb n] at hw
      have hw' := width_lt hb (by omega : 0 < n+1)
      unfold width at hw'
      linarith
  · obtain ⟨r,hr,hr',hh,hh'⟩ := hx
    have hm := mod_of_read (by omega : 0 < n) hh
      ((congrFun hr' n).trans (ha.matched n (by omega)).symm)
    rcases lt_trichotomy (r n) (a n) with hd|hd|hd
    · obtain ⟨u,hu,hs',h,ht⟩ := extend (k:=D+1-b) hb he (by omega) ha (by omega)
      refine ⟨u,hu,hs',h,?_⟩
      have ht' := lower_tail (n:=n) hb hu fun i hi => (ht i hi).1
      rw [Nat.cast_sub hDb,Nat.cast_add,Nat.cast_one,pref_congr (b:=b) (fun i hi => h i (Nat.lt_succ_of_le hi)),
        cut_step (by omega)] at ht'
      have hu' := upper_tail (n:=n) hb hr fun j _ => hr.bound j
      rw [cut_step (by omega),cut_congr hh (by omega)] at hu'
      have hi : (r n:ℝ)+1 ≤ a n := by exact_mod_cast hd
      have hw := width_lt hb (by omega : 0 < n)
      unfold width at hw
      linarith [mul_le_mul_of_nonneg_right hi (w_pos hb (by omega : 0 < n)).le]
    · exact ⟨r,hr,hr',hh.succ hd,hh'⟩
    · have := separate hm.symm hd
      have := hr.bound n
      omega

end
end OppositeCarries
