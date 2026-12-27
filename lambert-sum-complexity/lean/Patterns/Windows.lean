module
public import Patterns.ScaleStep

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

namespace Layer
open E257 Finish Real
variable {P : Scale} {K H R t r b C j : ℕ} {E : ℝ}

structure Windows (K H : ℕ) (P : Scale) : Prop where
  pos : 0 < P.Z
  big : exp ((K:ℝ)/2) ≤ log P.Z
  size : P.X = exp (P.U*log P.Z)
  stage : P.s ≤ K
  slope : P.U^8 ≤ exp ((K:ℝ)/2)
  room : 4*(H:ℝ)^(P.s+1) ≤ P.U

def X (H : ℕ) (Z : ℝ) (j : ℕ) := exp ((H:ℝ)^(j+1)*log Z)
def Y (H : ℕ) (Z : ℝ) (j : ℕ) := 3*X H Z j
def localScale (P : Scale) (H j : ℕ) (D : Finset ℕ) : Scale :=
  { P with X := X H P.Z (j+1), banned := P.banned ∪ D }

namespace Windows
variable (w : Windows K H P) (z : Rates b K R C t H E P.U)
include w z

theorem logZ : P.U ≤ log P.Z :=
  (le_self_pow₀ (by linarith [z.high] : 1 ≤ P.U) (by decide : 8 ≠ 0)).trans
    (w.slope.trans w.big)


theorem Zlarge : P.U ≤ P.Z := (w.logZ z).trans (log_le_self (w.pos).le)

omit w in
theorem high : 40000000000000 ≤ H :=
  (by exact_mod_cast (z.big.trans z.Et) : 40000000000000 ≤ t).trans z.tH

omit w in
theorem hK : K+1 ≤ H := by have := z.ruler; have := z.tH; omega

omit w in
theorem hR : R ≤ H := by have := z.ruler; have := z.tH; omega

omit w in
theorem powers (j : ℕ) : (H:ℝ) ≤ (H:ℝ)^(j+1) :=
  le_self_pow₀ (by exact_mod_cast (by have := high z; omega : 1 ≤ H)) (by omega)

theorem window (j : ℕ) (D : Finset ℕ) : World K H (localScale P H j D) := by
  have he := powers z (j+1)
  have hH : (1:ℝ) ≤ H := by exact_mod_cast (by have := high z; omega : 1 ≤ H)
  have hp := w.pos
  have hl : 0 ≤ log P.Z := by linarith [w.logZ z,z.high]
  refine ⟨?_,(le_log_iff_exp_le hp).mp (w.logZ z),?_,z.high,z.third,w.slope,hK z,w.stage,
    by have := high z; omega⟩
  · exact exp_le_exp.mpr (w.big.trans (le_mul_of_one_le_left hl (hH.trans he)))
  · change P.Z ≤ exp (log (exp _) / H)
    rw [log_exp,← log_le_iff_le_exp hp,le_div_iff₀ (by linarith : (0:ℝ)<H),mul_comm (log P.Z)]
    exact mul_le_mul_of_nonneg_right he hl

theorem mono (j : ℕ) : Y H P.Z j ≤ Y H P.Z (j+1) := by
  unfold Y X
  have hH : 1 ≤ (H:ℝ) := by exact_mod_cast (by have := high z; omega : 1 ≤ H)
  have hl : 0 ≤ log P.Z := by linarith [w.logZ z,z.high]
  gcongr
  omega

theorem below (hj : j ≤ P.s) : X H P.Z j ≤ P.X := by
  have hH : 1 ≤ (H:ℝ) := by exact_mod_cast (by have := high z; omega : 1 ≤ H)
  have hl : 0 ≤ log P.Z := by linarith [w.logZ z,z.high]
  unfold X
  rw [w.size]
  exact exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    ((pow_le_pow_right₀ hH (show j+1 ≤ P.s+1 from Nat.succ_le_succ hj)).trans (by linarith [w.room,z.high])) hl)

theorem slots_le (j : ℕ) : (slots P.s R t j:ℝ) ≤ P.Z := by
  refine le_trans ?_ (w.Zlarge z)
  refine le_trans ?_ z.third
  have h1 : P.s ≤ H := w.stage.trans ((Nat.le_succ _).trans (hK z))
  have h2 : slots P.s R t j ≤ H^4 := by
    unfold slots
    rw [show H^4 = H*(H*H*H) by ring]
    exact Nat.mul_le_mul ((Nat.sub_le _ _).trans h1)
      (Nat.mul_le_mul (Nat.mul_le_mul (hR z) z.tH) h1)
  exact_mod_cast h2.trans (Nat.pow_le_pow_right (by have := high z; omega) (by decide : 4 ≤ 32))

theorem setup (hr : r ≤ P.s) :
    t*r+r*(2*cost) ≤ t*t ∧
    t*log (Y H P.Z j) + r*(2*cost*log P.Z) ≤ log (X H P.Z (j+1))/300 := by
  have h1 : (r:ℝ) ≤ E := (Nat.cast_le.mpr (hr.trans w.stage)).trans (by linarith [z.k])
  have h2 : E^2 ≤ t := (pow_le_pow_right₀ z.E1.le (by decide : 2 ≤ 100)).trans z.first
  have h3 : 2*r ≤ t := by exact_mod_cast (by nlinarith [z.big] : (2:ℝ)*r ≤ t)
  have h4 : 2*cost ≤ t := by
    unfold cost
    exact_mod_cast (by linarith [z.big,z.Et] : (2:ℝ)*10000000 ≤ t)
  have h5 : 40000000000000 ≤ t := by exact_mod_cast z.big.trans z.Et
  constructor
  · nlinarith [Nat.mul_le_mul_left t h3,Nat.mul_le_mul_left r h4]
  have he : (1200:ℝ)*t ≤ H := by
    have hh : t^2 ≤ H := (Nat.pow_le_pow_right (by omega) (by decide : 2 ≤ 20)).trans z.second
    exact_mod_cast (by nlinarith : 1200*t ≤ H)
  have hp := powers z j
  have h6 : (2:ℝ)*cost ≤ (H:ℝ)^(j+1) :=
    (by exact_mod_cast h4.trans z.tH : (2:ℝ)*cost ≤ H).trans hp
  have hl := w.logZ z
  have h7 : 0 ≤ log P.Z := by linarith [z.high]
  have h8 : 1 ≤ (H:ℝ)^(j+1) := le_trans (by linarith [z.big,z.Et]) hp
  have h9 : log 3 ≤ (H:ℝ)^(j+1)*log P.Z := by
    linarith [log_le_self (by norm_num : (0:ℝ) ≤ 3),le_mul_of_one_le_left h7 h8,z.high]
  rw [Y, X,X,log_mul (by norm_num) (exp_pos _).ne',log_exp,log_exp,pow_succ _ (j+1)]
  have hx := mul_le_mul (h1.trans z.Et) (mul_le_mul_of_nonneg_right h6 h7)
    (by positivity) (Nat.cast_nonneg t)
  linarith only [hx,mul_le_mul_of_nonneg_left h9 (Nat.cast_nonneg t),
    mul_le_mul_of_nonneg_right he (mul_nonneg (by linarith : 0 ≤ (H:ℝ)^(j+1)) h7),
    show 0 ≤ (t:ℝ)*((H:ℝ)^(j+1)*log P.Z) by positivity]

end Windows
end Layer

end Patterns
