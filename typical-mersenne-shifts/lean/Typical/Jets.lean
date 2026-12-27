module
public import Typical.Transcendence

@[expose] public section

noncomputable section
namespace Typical
open Filter Topology Finset

def moment (p : ℕ) (A : Bits) (x : ℝ) := mass (powers x p) A

lemma dw {x : ℝ} (hx : x < 2) (n : ℕ) :
    HasDerivAt (fun t => w t n) (w x n ^ 2) x := by
  have h := (one_div_pos.mp (wp hx n)).ne'
  have k := ((hasDerivAt_const x (1:ℝ)).div
    ((hasDerivAt_const x ((2:ℝ)^(n+1))).sub (hasDerivAt_id' x)) h)
  convert k using 1
  · rfl
  simp [w]

lemma dterm {x : ℝ} (hx : x < 2) {p : ℕ} (hp : 0 < p) (A : Bits) (i : ℕ) :
    HasDerivAt (fun t => pick (powers t p) A i)
      (p * pick (powers x (p+1)) A i) x := by
  unfold pick powers
  split
  · convert (dw hx i).pow p using 1
    rw [mul_assoc,← pow_add,show p-1+2=p+1 by omega]
  · simpa using hasDerivAt_const x (0:ℝ)

lemma dmoment {t : ℝ} (ht : t ∈ shifts) {p : ℕ} (hp : 0 < p) (A : Bits) :
    HasDerivAt (moment p A) (p * moment (p+1) A t) t := by
  obtain ⟨b,hb,h2⟩ := exists_between ht.2
  have s : t ∈ Set.Ioo 0 b := ⟨ht.1,hb⟩
  have w0 := wtP (s:=t) ⟨ht.1.le,ht.2⟩ hp
  have w1 := wtP (s:=b) ⟨(ht.1.trans hb).le,h2⟩ (Nat.succ_pos p)
  have h (i : ℕ) (y : ℝ) (hy : y ∈ Set.Ioo 0 b) :
      ‖(p:ℝ) * pick (powers y (p+1)) A i‖ ≤ p * powers b (p+1) i := by
    have a := wtP (s:=y) ⟨hy.1.le,hy.2.trans h2⟩ (Nat.succ_pos p)
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _)
      (a.pick_range A i).1)]
    apply mul_le_mul_of_nonneg_left ((a.pick_range A i).2.trans _) (Nat.cast_nonneg _)
    exact pow_le_pow_left₀ (wp (hy.2.trans h2) _).le
      (one_div_le_one_div_of_le (one_div_pos.mp (wp h2 _)) (sub_le_sub_left hy.2.le _)) _
  have a := hasDerivAt_tsum_of_isPreconnected (g:=fun i x => pick (powers x p) A i)
    (g':=fun i x => (p:ℝ) * pick (powers x (p+1)) A i)
    (w1.sum.mul_left (p:ℝ)) isOpen_Ioo isPreconnected_Ioo
    (fun i _ hy => dterm (hy.2.trans h2) hp A i) h s (w0.selected A) s
  rw [tsum_mul_left] at a
  exact a

lemma jets (A : Bits) (j : ℕ) {t : ℝ} (ht : t ∈ shifts) :
    iteratedDeriv j (fun x => value x A) t = j.factorial * moment (j+1) A t := by
  induction j generalizing t with
  | zero =>
    simp only [iteratedDeriv_zero,Nat.factorial_zero, Nat.cast_one,one_mul,zero_add,
      moment,pw_one]
    rfl
  | succ j ih =>
    have h : iteratedDeriv j (fun x => value x A) =ᶠ[𝓝 t]
        fun x => j.factorial * moment (j+1) A x :=
      Eventually.mono (isOpen_Ioo.mem_nhds ht) fun _ h => ih h
    rw [iteratedDeriv_succ,h.deriv_eq,
      ((dmoment ht (Nat.succ_pos j) A).const_mul (j.factorial:ℝ)).deriv,
      Nat.factorial_succ,Nat.cast_mul]
    ring

end Typical
