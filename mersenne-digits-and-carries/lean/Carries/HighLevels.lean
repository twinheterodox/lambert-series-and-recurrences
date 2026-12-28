module
public import Carries.PartialCount
public import Carries.CutErgodic

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory
open scoped Classical

variable {A : Set ℕ} {d J B n : ℕ}

lemma step_summable {f : ℕ → ℝ} (ha : Antitone f) (hp : ∀ n, 0 ≤ f n)
    (hd : 0 < d) (hs : Summable fun i => f (d*i)) : Summable f := by
  have hh (n : ℕ) : (∑ i ∈ range (d*n), f i) ≤ d * ∑ i ∈ range n, f (d*i) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ,sum_range_add,sum_range_succ,mul_add]
      apply add_le_add ih
      calc
        _ ≤ ∑ _ ∈ range d, f (d*n) :=
          sum_le_sum fun i _ => ha (Nat.le_add_right _ _)
        _ = _ := by simp
  apply summable_of_sum_range_le hp (c := d * ∑' i, f (d*i))
  intro n
  have ht := sum_le_sum_of_subset_of_nonneg
    (range_mono (Nat.le_mul_of_pos_left n hd)) (fun i _ _ => hp i)
  exact ht.trans ((hh n).trans (mul_le_mul_of_nonneg_left
    (hs.sum_le_tsum _ fun i _ => hp _) (Nat.cast_nonneg d)))

def threshold (d J i : ℕ) : ℕ := 2^(d*(i+(J+1)))

lemma divergent_step (ha : ¬ Moderate A) (hd : 0 < d) (J) :
    ¬ Summable fun i => μ.real (over A (threshold d J i)) := by
  intro h
  apply ha
  refine step_summable (fun _ _ h => measureReal_mono (over_antitone
    (Nat.pow_le_pow_right (by decide) h))) (fun _ => measureReal_nonneg) hd ?_
  exact (summable_nat_add_iff (f := fun i => μ.real (over A (2^(d*i)))) (J+1)).mp h

lemma high_levels (ha : ¬ Moderate A) (hd : 0 < d) (J) :
    ∃ B n, 1 < ∑ i ∈ range B, μ.real {u | threshold d J i < number A n u} := by
  by_contra! h
  apply divergent_step ha hd J
  apply summable_of_sum_range_le (c := 1) fun _ => measureReal_nonneg
  intro B
  have ht (i : ℕ) : Tendsto (fun n => μ.real {u | threshold d J i < number A n u}) atTop
      (𝓝 (μ.real (over A (threshold d J i)))) :=
    union_prob (E := fun n => {u | threshold d J i < number A n u})
      (fun _ _ hb u hu => lt_of_lt_of_le hu (number_mono hb u))
  exact le_of_tendsto (tendsto_finsetSum _ fun i _ => ht i) (Eventually.of_forall (h B))

def height (A : Set ℕ) (n B d J : ℕ) (u : Cut) :=
  #{i ∈ range B | threshold d J i < number A n u}

lemma height_val (A n B d J) : Val n.factorial (height A n B d J) := by
  intro u v he
  simp only [height,number_val A n he]

lemma height_mean (A n B d J) :
    (∫ u, (height A n B d J u : ℝ) ∂μ) =
      ∑ i ∈ range B, μ.real {u | threshold d J i < number A n u} := by
  let E := fun i => {u | threshold d J i < number A n u}
  have he (i) : MeasurableSet (E i) := by
    apply Cyl.measurableSet (d := n.factorial) _ (Nat.factorial_pos n)
    intro u v h; simp only [E,Set.mem_ofPred_eq,number_cyl A n h]
  have hh : (fun u => (height A n B d J u : ℝ)) = fun u => ∑ i ∈ range B, digit (E i) u := by
    funext u
    trans ∑ i ∈ range B, if threshold d J i < number A n u then (1:ℝ) else 0
    · rw [sum_boole]; rfl
    exact sum_congr rfl fun i _ => by by_cases hu : threshold d J i < number A n u <;> simp [digit,E,hu]
  rw [hh,integral_finsetSum _ fun i _ => integrable_digit (he i)]
  exact sum_congr rfl fun i _ => integral_digit (he i)

lemma height_test {u : Cut} {i} (hi : i < height A n B d J u) :
    threshold d J i < number A n u := by
  by_contra! hh
  have he : {j ∈ range B | threshold d J j < number A n u} ⊆ range i := by
    intro j hj
    apply mem_range.mpr
    by_contra! h
    exact (mem_filter.mp hj).2.not_ge (hh.trans (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right h _))))
  exact hi.not_ge ((card_le_card he).trans_eq (card_range i))

end Carries
