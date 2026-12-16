module

public import PrimeWords.Scaling

@[expose] public section
noncomputable section
namespace PrimeWords
open Finset


def Near (B : ℕ) (E : ℝ) (a : ℤ) := ∃ z : ℤ, |(B:ℝ)*z - (a:ℝ)| ≤ E

variable {B b d : ℕ} {E : ℝ}

theorem Near.sub {a a' : ℤ} (ha : Near B E a) (ha' : Near B E a') :
    Near B (2*E) (a-a') := by
  obtain ⟨z,hz⟩ := ha
  obtain ⟨z',hz'⟩ := ha'
  refine ⟨z-z',?_⟩
  push_cast
  rw [show (B:ℝ)*(z-z':ℝ) - (a-a':ℝ) = (B*z-a)-(B*z'-a') by ring,two_mul]
  exact (abs_sub ..).trans (add_le_add hz hz')

theorem Near.impossible {a : ℤ} {T : ℕ} (h : Near (B*T) E (a*T)) (he : E < T)
    (ht : 0 < T) (hn : a ≠ 0) (ha : a.natAbs < B) : False := by
  obtain ⟨z,hz⟩ := h
  have hlt : |(((B:ℤ)*z-a:ℤ):ℝ)| *(T:ℝ) < 1*T := by
    have hx : |(((B:ℤ)*z-a:ℤ):ℝ)| *(T:ℝ) = |((B*T:ℕ):ℝ)*z - ((a*T:ℤ):ℝ)| := by
      push_cast
      rw [show (B:ℝ)*T*z - a*T = (B*z-a)*T by ring,abs_mul,abs_of_pos (by positivity : (0:ℝ) < T)]
    rw [hx,one_mul]
    exact hz.trans_lt he
  have heq : (B:ℤ)*z = a := by
    have hl : |(B:ℤ)*z-a| < 1 := by
      exact_mod_cast lt_of_mul_lt_mul_right hlt (by positivity)
    have := abs_lt.mp hl
    omega
  rw [← heq,Int.natAbs_mul,Int.natAbs_natCast] at ha
  have hz' : z.natAbs ≠ 0 := by
    intro he
    have : z = 0 := by omega
    simp [this,hn.symm] at heq
  exact ha.not_ge (Nat.le_mul_of_pos_right B (by omega))

theorem threshold {a : ℤ} (hb : 2 ≤ b) : ∃ z : ℕ, a.natAbs < b^(4*z+1) := by
  obtain ⟨z,hz⟩ := pow_unbounded_of_one_lt a.natAbs (by omega : 1 < b)
  exact ⟨z,hz.trans_le (Nat.pow_le_pow_right (by omega) (by omega))⟩

variable {α : Type} [DecidableEq α] [Finite α] {χ : ℕ → Option α} {f : ℕ → ℤ}
  {R C : ℕ} {w : Weights α}

theorem Weights.degree.uniform (h : w.degree d) (hd : 0 < d) (hb : 2 ≤ b)
    (hc : Rich χ) (hf : Sparse f R C) (ha : AllWhole b (w.digit χ f)) (z : ℕ) :
    ∃ (t N : ℕ) (E : ℝ), 0 < t ∧ (2:ℝ)^d*E < (t:ℝ)^d ∧
      ∀ P, Beyond N P → #P.primeFactors ≤ (d+R)*t →
        Near (b^(4*z+1)*t^d) E (w.digit χ f P - w.digit χ f 1) := by
  obtain ⟨g,t,E,ht,he,hh,hu⟩ := scaling hb hd w.cost C R z
  obtain ⟨H,A,r,N,hH,sy,avail⟩ := design_trials hf hc g d ((d+R)*t)
  obtain ⟨Y',m',gg⟩ := avail 1 (by simp [Beyond])
  refine ⟨t,N,E,ht,hh,fun P hp hm => ?_⟩
  obtain ⟨Y,m,hh⟩ := avail _ hp
  obtain ⟨j,hj⟩ := h.estimate hd ht sy hh hH hm gg hb ha
  refine ⟨j,?_⟩
  rw [← he,Nat.cast_pow,Int.cast_sub]
  exact hj.trans hu

end PrimeWords
