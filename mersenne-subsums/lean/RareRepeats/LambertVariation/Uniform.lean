module

public import RareRepeats.LambertVariation.Loss

@[expose] public section
noncomputable section
namespace LambertVariation.Sieve.Schedule
open Finset Real
open scoped Classical
variable (P : Schedule) {a n i j : ℕ}

def cap (N j g : ℕ) : ℝ :=
  96 * exp 2000 * (N:ℝ)^133 * ((j:ℝ)+1)^134 * (g.divisors.card:ℝ)^8

def Over (a i j n : ℕ) : Prop :=
  let g := (a+P.s i j).gcd P.W
  cap P.N j g < (((n+P.s i j)/g).divisors.card:ℝ)

theorem at_depth (hi : i ∈ P.rows) (hj : j ∈ Icc 1 P.H)
    (hy : ∀ n ∈ (P.sample a).pool, ((n+P.s i j:ℕ):ℝ) ≤ exp (100000*P.t)) :
    (P.sample a).Loss (P.Over a i j) (1/((j:ℝ)*(j+1)) / (16*P.N)) := by
  let g := (a+P.s i j).gcd P.W
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ P.hw
  have hgp := count_pos hg
  have hn := P.pos
  have h1 : 0 < j := (mem_Icc.mp hj).1
  refine Sample.loss_threshold (f:=fun n => (((n+P.s i j)/g).divisors.card:ℝ))
    (fun _ _ => Nat.cast_nonneg _) ?_ (show 0 < cap P.N j g by unfold cap;positivity)
  refine (P.budget hi hj (g:=g) rfl hy).trans (mul_le_mul_of_nonneg_left ?_
    (P.sample a).base_nn)
  unfold cap
  rw [mul_pow,show 134=132+2 from rfl,pow_add _ 132 2,show 133=132+1 from rfl,pow_succ _ 132]
  field_simp
  have hh := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (show (j:ℝ) ≤ j+1 by linarith) 133) (pow_nonneg (Nat.cast_nonneg (α:=ℝ) g.divisors.card) 8)
  change 6 * (j:ℝ)^133 * (g.divisors.card:ℝ)^8 * 16 ≤ ((j:ℝ)+1)^133 * 96 * (g.divisors.card:ℝ)^8
  linarith only [hh]

def Excess (a n : ℕ) := ∃ i ∈ P.rows, ∃ j ∈ Icc 1 P.H, P.Over a i j n

theorem excess (a : ℕ)
    (hy : ∀ i ∈ P.rows, ∀ j ∈ Icc 1 P.H,
      ∀ n ∈ (P.sample a).pool, ((n+P.s i j:ℕ):ℝ) ≤ exp (100000*P.t)) :
    (P.sample a).Loss (P.Excess a) (1/16) := by
  have hn := P.pos
  have row (i) (hi : i ∈ P.rows) :
      (P.sample a).Loss (fun n => ∃ j ∈ Icc 1 P.H, P.Over a i j n) (1/(16*P.N)) := by
    refine (Sample.loss_any (fun j hj => P.at_depth hi hj (hy i hi j hj))).weaken ?_
    simp only [div_eq_mul_inv, ← sum_mul]
    simp only [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (inv_pairs _) (by positivity)
  refine (Sample.loss_list row).weaken ?_
  rw [← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith [show (P.rows.card:ℝ) ≤ P.N by exact_mod_cast P.few]

theorem load (hn : n ∈ (P.sample a).pool) (he : ¬P.Excess a n)
    (hi : i ∈ P.rows) (hj : j ∈ Icc 1 P.H) :
    let g := (a+P.s i j).gcd P.W
    ((n+P.s i j).divisors.card:ℝ) ≤ cap P.N j g * g.divisors.card := by
  let g := (a+P.s i j).gcd P.W
  have h : (((n+P.s i j)/g).divisors.card:ℝ) ≤ cap P.N j g :=
    le_of_not_gt fun h => he ⟨i,hi,j,hj,h⟩
  have hd : g ∣ n+P.s i j := by
    change ((P.sample a).a+P.s i j).gcd (P.sample a).W ∣ _
    rw [← (P.sample a).gcd_at hn _]
    exact Nat.gcd_dvd_left _ _
  have h1 := count_mul ((n+P.s i j)/g) g
  rw [Nat.div_mul_cancel hd] at h1
  exact le_trans (by exact_mod_cast h1) (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _))

end LambertVariation.Sieve.Schedule
