module
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Push
@[expose] public section
open Filter Finset
open scoped Classical Topology
noncomputable section
namespace NormalLambert

/-- Indices start at one. Index zero is a fixed dummy coordinate. -/
def Digits (q : ℕ) (a : ℕ → ℕ) : Prop := a 0 = 0 ∧ ∀ i, a i < q

def Block (a : ℕ → ℕ) (s : ℕ) (u : ℕ → ℕ) (n : ℕ) : Prop :=
  ∀ j < s, a (n + 1 + j) = u j

/-- The first N starting positions. Occurrences can overlap. -/
def Normal (q : ℕ) (a : ℕ → ℕ) : Prop :=
  ∀ s : ℕ, 0 < s → ∀ u : ℕ → ℕ, (∀ j < s, u j < q) →
    Tendsto (fun N : ℕ => (((range N).filter (Block a s u)).card : ℝ) / N)
      atTop (𝓝 ((1 / (q : ℝ)) ^ s))

def remainder (b : ℕ) (a : ℕ → ℕ) (n : ℕ) : ℝ :=
  ∑' i : ℕ, (a (n + 1 + i) : ℝ) / (b : ℝ) ^ (i + 1)

def code (b : ℕ) (a : ℕ → ℕ) : ℝ := remainder b a 0

variable {b q : ℕ} {a : ℕ → ℕ}

lemma rem_bounds (hb : 2 ≤ b) (ha : Digits q a) (n : ℕ) :
    Summable (fun i : ℕ => (a (n + 1 + i) : ℝ) / (b : ℝ) ^ (i + 1)) ∧
    0 ≤ remainder b a n ∧ remainder b a n ≤ ((q : ℝ) - 1) / (b - 1 : ℝ) := by
  have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
  have bp : (0 : ℝ) < b := by linarith
  have g := (hasSum_geometric_of_lt_one (by positivity : (0 : ℝ) ≤ 1 / b)
    ((div_lt_iff₀ bp).2 (by linarith))).mul_left (((q : ℝ) - 1) / b)
  have h : ∀ i : ℕ, (a (n + 1 + i) : ℝ) / (b : ℝ) ^ (i + 1) ≤
      ((q : ℝ) - 1) / b * (1 / (b : ℝ)) ^ i := by
    intro i
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_div, pow_succ']
    have hi : (a (n + 1 + i) : ℝ) + 1 ≤ q := by exact_mod_cast ha.2 _
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  have hs := Summable.of_nonneg_of_le (fun i => by positivity) h g.summable
  refine ⟨hs, tsum_nonneg (fun i => by positivity), ?_⟩
  unfold remainder
  refine (hs.tsum_le_tsum h g.summable).trans ?_
  rw [g.tsum_eq]
  have : (0 : ℝ) < b - 1 := by linarith
  apply le_of_eq
  rw [← div_eq_mul_inv, div_div]
  congr 1
  field_simp

lemma rem_step (hb : 2 ≤ b) (ha : Digits q a) (n : ℕ) :
    (b : ℝ) * remainder b a n = a (n + 1) + remainder b a (n + 1) := by
  have bp : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  unfold remainder
  rw [(rem_bounds hb ha n).1.tsum_eq_zero_add, mul_add, ← tsum_mul_left]
  congr 1
  · simp only [Nat.add_zero, Nat.zero_add, pow_one]
    field_simp
  · apply tsum_congr
    intro i
    rw [show n + 1 + (i + 1) = n + 1 + 1 + i by omega, pow_succ _ (i+1)]
    field_simp

lemma normal_word (hq : 2 ≤ q) (hn : Normal q a) (s : ℕ) :
    ∃ n, Block a (s+1) (fun j => if j = s then 1 else 0) n := by
  have t := hn (s+1) (by omega) (fun j => if j = s then 1 else 0)
    (fun j _ => by split <;> omega)
  have qp : 0 < q := by omega
  obtain ⟨N,hN⟩ := (tendsto_order.1 t).1 0 (by positivity) |>.exists
  obtain ⟨n,hh⟩ := card_pos.mp (show 0 < ((range N).filter
      (Block a (s+1) (fun j => if j = s then 1 else 0))).card from by
    by_contra! he
    simp [Nat.eq_zero_of_le_zero he] at hN)
  exact ⟨n,(mem_filter.mp hh).2⟩

theorem ordinary (hb : 2 ≤ b) (hq : 2 ≤ q) (ha : Digits q a) (hn : Normal q a) :
    Irrational (code b a) := by
  intro hr
  obtain ⟨r,hr⟩ := hr
  have hden : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  have hint : ∀ n : ℕ, ∃ z : ℤ, (r.den : ℝ) * remainder b a n = z := by
    intro n
    induction n with
    | zero =>
      refine ⟨r.num, ?_⟩
      change (r.den : ℝ) * code b a = _
      rw [← hr, Rat.cast_def]
      field_simp
    | succ n ih =>
      obtain ⟨z,hz⟩ := ih
      refine ⟨(b : ℤ) * z - r.den * (a (n+1) : ℤ), ?_⟩
      push_cast
      rw [← hz, show remainder b a (n+1) =
        (b : ℝ) * remainder b a n - a (n+1) by linarith [rem_step hb ha n]]
      ring
  have hb' : (1 : ℝ) < b := by exact_mod_cast hb
  obtain ⟨s,hs⟩ := pow_unbounded_of_one_lt
    ((r.den : ℝ) * (1 + ((q : ℝ) - 1) / (b - 1 : ℝ))) hb'
  obtain ⟨n,hw⟩ := normal_word hq hn s
  have shift (i : ℕ) (hi : i ≤ s) :
      (b : ℝ) ^ i * remainder b a n = remainder b a (n+i) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have zero : a (n+i+1) = 0 := by
        rw [show n+i+1 = n+1+i by omega, hw i (by omega)]
        simp [show i ≠ s by omega]
      rw [pow_succ', mul_assoc, ih (by omega), rem_step hb ha, zero, Nat.cast_zero, zero_add]
      rfl
  obtain ⟨z,hz⟩ := hint n
  have heq : (b : ℝ) ^ (s+1) * (z : ℝ) =
      (r.den : ℝ) * (1 + remainder b a (n+s+1)) := by
    have one : a (n+s+1) = 1 := by
      rw [show n+s+1 = n+1+s by omega, hw s (by omega)]
      simp
    rw [← hz, mul_left_comm, pow_succ', mul_assoc (b : ℝ),
      shift s le_rfl, rem_step hb ha, one, Nat.cast_one]
  have h := (rem_bounds hb ha (n+s+1)).2
  have hpos : 0 < (z : ℝ) := by
    apply pos_of_mul_pos_right (a := (b : ℝ) ^ (s+1)) _ (by positivity)
    rw [heq]
    exact mul_pos hden (by linarith [h.1])
  have z1 : (1 : ℝ) ≤ z := by exact_mod_cast (show (1 : ℤ) ≤ z from
    (show (0 : ℤ) < z by exact_mod_cast hpos))
  have lower := le_mul_of_one_le_right (by positivity : 0 ≤ (b : ℝ) ^ (s+1)) z1
  rw [heq] at lower
  exact (not_lt.mpr ((pow_le_pow_right₀ hb'.le (Nat.le_succ s)).trans
    (lower.trans (mul_le_mul_of_nonneg_left (by gcongr; exact h.2) hden.le)))) hs

end NormalLambert
