module
public import OppositeCarries.Carry

@[expose] public section

namespace OppositeCarries
open Finset Filter
open scoped Classical Topology
noncomputable section

variable {a a' e : Row} {b D n k i : ℕ} {x : ℝ}

lemma upper_tail (hb : 2 ≤ b) (ha : Valid D a) (h : ∀ i > n, a i ≤ k) :
    value a b - pref b a n ≤ (k:ℝ)*mass b n := by
  have hs := after hb ha.digits.2 n
  have ht := (mass_sum hb n).mul_left (k:ℝ)
  rw [← hs.tsum_eq,← ht.tsum_eq]
  exact hs.summable.tsum_le_tsum (fun i => mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (h _ (by omega))) (w_pos hb (by omega)).le) ht.summable

lemma lower_tail (hb : 2 ≤ b) (ha : Valid D a) (h : ∀ i > n, k ≤ a i) :
    (k:ℝ)*mass b n ≤ value a b - pref b a n := by
  have hs := after hb ha.digits.2 n
  have ht := (mass_sum hb n).mul_left (k:ℝ)
  rw [← hs.tsum_eq,← ht.tsum_eq]
  exact ht.summable.tsum_le_tsum (fun i => mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (h _ (by omega))) (w_pos hb (by omega)).le) hs.summable

lemma pref_two (ha : Valid D a) (b : ℕ) : pref b a 2 = 0 := by
  apply sum_eq_zero
  intro i hi
  rw [ha.start i (mem_range.mp hi),Nat.cast_zero,zero_mul]

def cut (b : ℕ) (a : Row) (n : ℕ) : ℝ := pref b a (n-1)

lemma cut_congr (h : Before n a a') (hn : 0 < n) : cut b a n = cut b a' n :=
  pref_congr fun i hi => h i (by omega)

lemma cut_step (hn : 0 < n) : pref b a n = cut b a n + a n * w b n := by
  cases n with
  | zero => omega
  | succ i => exact pref_step b a i

/-- The finite conditions before column n. -/
structure Fits (b D : ℕ) (e : Row) (n : ℕ) (a : Row) : Prop where
  start : ∀ i < 3, a i = 0
  bounded : ∀ i < n, a i ≤ D
  matched : Before n (read b a) e

lemma Fits.push (h : Fits b D e n a) (hn : 3 ≤ n) (hd : a n ≤ D)
    (hr : (incoming b a n + a n)%b = e n) : Fits b D e (n+1) a := by
  refine ⟨h.start,?_,h.matched.succ ((read_at (by omega)).trans hr)⟩
  intro i hi
  rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hl|rfl
  · exact h.bounded i hl
  · exact hd

lemma extend (hb : 2 ≤ b) (he : Message b e) (hn : 3 ≤ n)
    (h : Fits b D e n a) (hk : k+b ≤ D+1) :
    ∃ u, Valid D u ∧ read b u = e ∧ Before n u a ∧ ∀ i ≥ n, k ≤ u i ∧ u i < k+b := by
  let f := fun i (v : Row) => if i < n then a i else pick b k (incoming b v i) (e i)
  let u := gen f
  have hu (i : ℕ) : u i = f i u := by
    apply gen_eq
    intro j v v' hv
    dsimp [f]
    rw [incoming_eq (b:=b) hv]
  have ha : Before n u a := by
    intro i hi
    rw [hu]
    exact ite_eq_left hi
  have hs (i : ℕ) (hi : n ≤ i) : u i = pick b k (incoming b u i) (e i) := by
    rw [hu]
    exact ite_eq_right (by omega)
  have ht (i : ℕ) (hi : n ≤ i) : k ≤ u i ∧ u i < k+b := by
    rw [hs i hi]
    exact pick_range hb _ _ _
  refine ⟨u,⟨fun i hi => (ha i (by omega)).trans (h.start i hi),?_⟩,?_,ha,ht⟩
  · intro i
    by_cases hi : i < n
    · rw [ha i hi]
      exact h.bounded i hi
    · have := (ht i (by omega)).2
      omega
  · funext i
    by_cases hi : i < n
    · exact (ha.read_eq i hi).trans (h.matched i hi)
    rw [read_at (by omega),hs i (by omega)]
    exact pick_ok hb (he.lt hb i) _ _

lemma fits_three (he : Message b e) (h : ∀ i < 3, a i = 0) (D : ℕ) : Fits b D e 3 a := by
  refine ⟨h,fun i hi => by rw [h i hi]; omega,?_⟩
  intro i hi
  have ha : Before 3 a (fun _ => 0) := h
  rw [ha.read_eq (b:=b) i hi,Valid.start he i hi]
  interval_cases i <;> simp [read,carry,F]

lemma first_diff (h : Before n a a') (hne : a ≠ a') :
    ∃ i ≥ n, Before i a a' ∧ a i ≠ a' i := by
  have he : ∃ i, a i ≠ a' i := Function.ne_iff.mp hne
  have hi := Nat.find_spec he
  exact ⟨Nat.find he,le_of_not_gt (fun hl => hi (h _ hl)),
    fun j hj => not_ne_iff.mp (Nat.find_min he hj),hi⟩

lemma least_value (hb : 2 ≤ b) (hn : 3 ≤ n) (ha : Valid D a) (ha' : Valid D a')
    (he : read b a = read b a') (h : Before n a a') (ht : ∀ i ≥ n, a i < b) :
    value a b ≤ value a' b := by
  by_cases hh : a = a'
  · exact le_of_eq (congrArg (fun u => value u b) hh)
  obtain ⟨i,hi,hh',hd⟩ := first_diff h hh
  have hh₁ := mod_of_read (by omega : 0 < i) hh' (congrFun he i)
  have hh₂ : a i < a' i := by
    by_contra! hl
    have := separate hh₁.symm (by omega)
    have := ht i hi
    omega
  have hp := w_pos hb (by omega : 0 < i)
  have hu := upper_tail (n:=i) (k:=b-1) hb ha fun j hj => by have := ht j (by omega); omega
  rw [Nat.cast_sub (by omega : 1 ≤ b),Nat.cast_one,cut_step (by omega),cut_congr hh' (by omega)] at hu
  have hl := (pref_error hb ha'.digits.2 i).1
  rw [cut_step (by omega)] at hl
  have hw := width_lt hb (by omega : 0 < i)
  unfold width at hw
  have hm : (a i:ℝ)+1 ≤ a' i := by exact_mod_cast hh₂
  linarith [mul_le_mul_of_nonneg_right hm hp.le]

lemma greatest_value (hb : 2 ≤ b) (hD : b ≤ D+1) (hn : 3 ≤ n)
    (ha : Valid D a) (ha' : Valid D a') (he : read b a = read b a')
    (h : Before n a a') (ht : ∀ i ≥ n, D+1-b ≤ a' i) :
    value a b ≤ value a' b := by
  by_cases hh : a = a'
  · exact le_of_eq (congrArg (fun u => value u b) hh)
  obtain ⟨i,hi,hh',hd⟩ := first_diff h hh
  have hh₁ := mod_of_read (by omega : 0 < i) hh' (congrFun he i)
  have hh₂ : a i < a' i := by
    by_contra! hl
    have := separate hh₁.symm (by omega)
    have := ht i hi
    have := ha.bound i
    omega
  have hu := upper_tail (n:=i) hb ha fun j _ => ha.bound j
  rw [cut_step (by omega),cut_congr hh' (by omega)] at hu
  have hl := lower_tail (n:=i) hb ha' fun j hj => ht j (by omega)
  rw [Nat.cast_sub hD,Nat.cast_add,Nat.cast_one,cut_step (by omega)] at hl
  have hw := width_lt hb (by omega : 0 < i)
  unfold width at hw
  have hm : (a i:ℝ)+1 ≤ a' i := by exact_mod_cast hh₂
  linarith [mul_le_mul_of_nonneg_right hm (w_pos hb (by omega : 0 < i)).le]

def Common (b D n : ℕ) (y : ℝ) : Prop :=
  ((b:ℝ)-1)*mass b n ≤ y ∧ y ≤ ((D:ℝ)+1-b)*mass b n

lemma endpoints (hb : 2 ≤ b) (hD : b ≤ D+1) (he : Message b e) :
    ∃ l u, Valid D l ∧ Valid D u ∧ read b l = e ∧ read b u = e ∧
      (∀ i ≥ 3, l i < b) ∧ (∀ i ≥ 3, D+1-b ≤ u i) := by
  have h := fits_three (a:=fun _ => 0) he (fun _ _ => rfl) D
  obtain ⟨l,hl,hr,_,ht⟩ := extend (k:=0) hb he (by decide) h (by omega)
  obtain ⟨u,hu,hs,_,hv⟩ := extend (k:=D+1-b) hb he (by decide) h (by omega)
  exact ⟨l,u,hl,hu,hr,hs,fun i hi => by simpa using (ht i hi).2,fun i hi => (hv i hi).1⟩

end
end OppositeCarries
