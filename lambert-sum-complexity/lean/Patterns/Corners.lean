module
public import Patterns.Signed

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

open E257 Matrix
variable {P : Scale} {K N r b Q : ℕ} {f u : ℕ → ℤ}
variable {ι : Type} [Fintype ι]

/-- All corners of every column run through the same array of labels. -/
structure Corners (ι : Type) (P : Scale) (K N r : ℕ) where
  path : ι → Paths P K N r
  anchor : ι
  weight : Fin N → ι → ℤ
  labs : ∀ x, (path x).lab = (path anchor).lab
  cores : ∀ x, (path x).core = (path anchor).core
  codes : ∀ x, (path x).code = (path anchor).code

namespace Corners
variable (c : Corners ι P K N r)

def readings (v : ℕ → ℤ) (k : ℕ) : Matrix (Fin N) (Fin N) ℤ := Matrix.of fun i j =>
  ∑ x, c.weight j x * v ((c.path x).start i j + k)

def signal (b : ℕ) (f : ℕ → ℤ) (i j : Fin N) : ℝ :=
  ∑ x, (c.weight j x : ℝ) * tail b f ((c.path x).start i j + K)

theorem decompose (hu : Integral b f Q u) (hn : ¬ Witness (Function.support f) P) :
    ∃ C : Matrix (Slot K P.s r) (Fin N) ℤ, c.readings u K =
      ((-(Q:ℤ)) • left f (c.path c.anchor) b) * C + (b:ℤ)^K • c.readings u 0 := by
  choose A hA using fun x => early_factor f (c.path x) hn b
  refine ⟨Matrix.of fun l j => ∑ x, c.weight j x * A x l j, ?_⟩
  ext i j
  rw [Matrix.smul_mul,Matrix.add_apply,Matrix.smul_apply,Matrix.smul_apply,smul_eq_mul,smul_eq_mul,Matrix.mul_apply]
  simp only [readings, of_apply, Nat.add_zero, mul_sum]
  rw [sum_comm (s := univ) (t := univ) (f := fun l x => -(Q:ℤ) *
    (left f (c.path c.anchor) b i l * (c.weight j x * A x l j))), ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have h := hA x i j
  rw [left_eq f (c.path x) (c.path c.anchor) (c.labs x) (c.cores x) (c.codes x),
    Matrix.mul_apply] at h
  have p := backward f hu.step ((c.path x).start i j) K
  rw [show (∑ l, -(Q:ℤ) * (left f (c.path c.anchor) b i l * (c.weight j x * A x l j))) =
      -(Q:ℤ) * c.weight j x * early f (c.path x) b i j by
    rw [h, mul_sum]
    exact sum_congr rfl fun _ _ => by ring]
  unfold early
  rw [p]
  ring

theorem size_eq (hu : Integral b f Q u) (i j : Fin N) :
    (↑|c.readings u K i j| : ℝ) = (Q:ℝ)*|c.signal b f i j| := by
  rw [Int.cast_abs, ← Nat.abs_cast (R:=ℝ) Q, ← abs_mul]
  simp only [readings, of_apply, Int.cast_sum, Int.cast_mul, hu.eqn, signal, mul_sum]
  exact congrArg _ (sum_congr rfl fun _ _ => by ring)

theorem reject (hu : Integral b f Q u) (hb : 2 ≤ b)
    (hbudget : 1 + K * P.s * r ≤ N) {B : ℝ}
    (hdom : ∀ j, (∑ i ∈ univ.erase j, |c.signal b f i j|) < |c.signal b f j j|)
    (hbound : ∀ j, (Q:ℝ) * (∑ i, |c.signal b f i j|) ≤ B)
    (hsize : B ^ N < (b:ℝ) ^ (K * (N - (1 + K * P.s * r)))) :
    Witness (Function.support f) P := by
  classical
  by_contra hn
  obtain ⟨C,hC⟩ := c.decompose hu hn
  have hc : Fintype.card (Slot K P.s r) = 1 + K * P.s * r := by
    simp [Slot,mul_assoc,add_comm]
  apply impossible_matrix _ _ _ _ (K:=K) hb _ hC
  · intro j
    apply (Int.cast_lt (R:=ℝ)).mp
    rw [Int.cast_sum,c.size_eq hu]
    simp_rw [c.size_eq hu]
    rw [← mul_sum]
    exact mul_lt_mul_of_pos_left (hdom j) (by exact_mod_cast hu.pos)
  · rw [hc,Fintype.card_fin]
    apply (Int.cast_lt (R:=ℝ)).mp
    rw [Int.cast_prod,Int.cast_pow,Int.cast_natCast]
    refine lt_of_le_of_lt ?_ hsize
    have aux : (∏ _ : Fin N, B) = B ^ N := by simp
    rw [← aux]
    apply prod_le_prod₀
    · intro i _
      exact_mod_cast (show 0 ≤ ∑ j, |c.readings u K j i| from sum_nonneg fun _ _ => abs_nonneg _)
    · intro j _
      rw [Int.cast_sum]
      simp_rw [c.size_eq hu]
      rw [← mul_sum]
      exact hbound j
  · rw [hc,Fintype.card_fin]
    exact hbudget
end Corners

end Patterns
