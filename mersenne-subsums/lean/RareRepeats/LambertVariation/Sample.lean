module

public import RareRepeats.LambertVariation.Rational
public import Mathlib.Data.Int.CardIntervalMod
public import Mathlib.Data.Nat.ChineseRemainder

@[expose] public section
noncomputable section
namespace LambertVariation
open Finset Real
open scoped Classical
/- Adapted from twinheterodox, Reciprocal mass of rational Lambert sums, LiftCount and Sample. -/
def mark (P : Prop) : ℝ := if P then 1 else 0

@[simp] theorem mark_yes {P : Prop} (h : P) : mark P = 1 := ite_eq_left h
@[simp] theorem mark_no {P : Prop} (h : ¬ P) : mark P = 0 := ite_eq_right h
theorem mark_nn (P : Prop) : 0 ≤ mark P := by unfold mark; split <;> norm_num

theorem mark_le {P Q : Prop} (h : P → Q) : mark P ≤ mark Q := by
  by_cases hp : P
  · rw [mark_yes hp,mark_yes (h hp)]
  · rw [mark_no hp]; exact mark_nn Q

theorem count_mark {ι : Type} (s : Finset ι) (P : ι → Prop) [DecidablePred P] :
    ∑ i ∈ s, mark (P i) = (#(s.filter P):ℝ) := by
  trans ∑ i ∈ s, if P i then (1:ℝ) else 0
  · exact sum_congr rfl fun i _ => by by_cases h : P i <;> simp [mark,h]
  simp only [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
namespace Sieve

abbrev Weight := ℕ → ℝ

def test (R M a : ℕ) (f : Weight) := ∑ n ∈ range R, mark (n ≡ a [MOD M]) * f n
def avg (L : ℕ) (f : Weight) := (∑ n ∈ range L, f n) / (L:ℝ)
def mask (M a : ℕ) (f : Weight) : Weight := fun n => mark (n ≡ a [MOD M]) * f n

def Period (K : ℕ) (f : Weight) := ∀ n n' : ℕ, n ≡ n' [MOD K] → f n = f n'
def Unit (f : Weight) := ∀ n, 0 ≤ f n ∧ f n ≤ 1

variable {R K L M a : ℕ} {f g : Weight}

/- Adapted from twinheterodox, Reciprocal Fibonacci and Lucas sums, Sample. -/
theorem ap_bounds (R a : ℕ) (hM : 0 < M) :
    (R:ℝ)/M-1 < test R M a 1 ∧ test R M a 1 < (R:ℝ)/M+1 := by
  have he := Nat.count_modEq_card_eq_ceil R hM a
  rw [Nat.count_eq_card_filter_range] at he
  let z := ((R:ℚ) - ↑(a % M)) / M
  have hc : (⌈z⌉:ℝ) = test R M a 1 := by
    dsimp [z]
    rw [← he]
    simp only [test, Pi.one_apply,mul_one,count_mark,Int.cast_natCast]
  have hl : (z:ℝ) ≤ ↑⌈z⌉ := by exact_mod_cast Int.le_ceil z
  have hu : (⌈z⌉:ℝ) < ↑z + 1 := by exact_mod_cast Int.ceil_lt_add_one z
  rw [hc] at hl hu
  dsimp [z] at hl hu
  push_cast at hl hu
  rw [sub_div] at hl hu
  have hm : ((a % M : ℕ):ℝ) / M < 1 :=
    (div_lt_one (by positivity : (0:ℝ) < M)).mpr (by exact_mod_cast Nat.mod_lt a hM)
  have h0 : (0:ℝ) ≤ ↑(a % M) / M := by positivity
  constructor <;> linarith

theorem ap_exact (a : ℕ) (hM : 0 < M) (hd : M ∣ L) :
    test L M a 1 = (L:ℝ) / M := by
  obtain ⟨k,rfl⟩ := hd
  have h := ap_bounds (M*k) a hM
  have he : (↑(M*k:ℕ):ℝ)/M = k := by push_cast; field_simp
  rw [he] at h ⊢
  simp only [test,Pi.one_apply,mul_one,count_mark] at h ⊢
  obtain ⟨h₁,h₂⟩ := h
  have h₃ := sub_lt_iff_lt_add.mp h₁
  exact_mod_cast (Nat.le_antisymm (Nat.le_of_lt_succ (by exact_mod_cast h₂))
    (Nat.le_of_lt_succ (by exact_mod_cast h₃)))

theorem test_mono (R M a : ℕ) (h : ∀ n, f n ≤ g n) : test R M a f ≤ test R M a g :=
  sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (h n) (mark_nn _)

theorem avg_mono (L : ℕ) (h : ∀ n, f n ≤ g n) : avg L f ≤ avg L g :=
  div_le_div_of_nonneg_right (sum_le_sum fun n _ => h n) (by positivity)

theorem avg_const (hL : 0 < L) (x : ℝ) : avg L (fun _ => x) = x := by
  rw [avg,sum_const,card_range,nsmul_eq_mul]
  field_simp

theorem avg_unit (hL : 0 < L) (h : Unit f) : 0 ≤ avg L f ∧ avg L f ≤ 1 := by
  exact ⟨(avg_const hL 0).symm.le.trans (avg_mono _ fun n => (h n).1),
    (avg_mono L (g := fun _ => 1) (fun n => (h n).2)).trans_eq (avg_const hL _)⟩

theorem mark_pair (P Q : Prop) : mark P * mark Q = mark (P ∧ Q) := by
  by_cases hp : P <;> by_cases hq : Q <;> simp [mark,hp,hq]

theorem crt {a b : ℕ} (h : M.Coprime K) (n : ℕ) :
    n ≡ a [MOD M] ∧ n ≡ b [MOD K] ↔ n ≡ (Nat.chineseRemainder h a b).val [MOD M*K] := by
  obtain ⟨h₁,h₂⟩ := (Nat.chineseRemainder h a b).property
  rw [← Nat.modEq_and_modEq_iff_modEq_mul h]
  exact and_congr ⟨fun h => h.trans h₁.symm,fun h => h.trans h₁⟩
    ⟨fun h => h.trans h₂.symm,fun h => h.trans h₂⟩

theorem test_mask (a b : ℕ) (h : M.Coprime K) :
    test R M a (mask K b f) = test R (M*K) (Nat.chineseRemainder h a b).val f := by
  refine sum_congr rfl fun n _ => ?_
  rw [mask,← mul_assoc,mark_pair,crt h]

theorem avg_mask (a : ℕ) : avg L (mask M a f) = test L M a f / L := rfl

theorem indicator (hL : 0 < L) (a : ℕ) (hM : 0 < M) (hd : M ∣ L) :
    avg L (mask M a 1) = 1 / (M:ℝ) := by
  rw [avg_mask,ap_exact _ hM hd]
  field_simp

end Sieve
end LambertVariation
