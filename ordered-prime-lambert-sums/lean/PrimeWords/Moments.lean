module

public import PrimeWords.Ratio

@[expose] public section
noncomputable section
namespace PrimeWords
open Finset

namespace Screen
open CoprimeSums.Sieve
variable {w v : Weight} {r s E F : ℝ} {S T : Finset ℕ} {B : ℕ → Finset ℕ}


def small (D : Finset ℕ) (X : ℕ) := (∏ p ∈ D, p) ≤ 2*X^2

instance (D : Finset ℕ) (X : ℕ) : Decidable (small D X) := by unfold small; infer_instance

theorem half {A : Finset ℕ} {X : ℕ} (h : ∏ p ∈ A, p ≤ (2*X^2)^2) :
    2^#A ≤ 2 * #(A.powerset.filter fun D => small D X) := by
  have hl : #(A.powerset.filter fun D => ¬small D X) ≤
      #(A.powerset.filter fun D => small D X) := by
    apply card_le_card_of_injOn (fun D => A \ D)
    · intro D hD
      obtain ⟨ha,hg⟩ := mem_filter.mp hD
      refine mem_filter.mpr ⟨mem_powerset.mpr sdiff_subset,?_⟩
      by_contra hb
      have lt := Nat.mul_lt_mul_of_lt_of_lt (lt_of_not_ge hb) (lt_of_not_ge hg)
      rw [prod_sdiff (mem_powerset.mp ha),← sq] at lt
      exact lt.not_ge h
    intro D hD E hE he
    dsimp only at he
    rw [← Finset.sdiff_sdiff_eq_self (mem_powerset.mp (mem_filter.mp hD).1),he,
      Finset.sdiff_sdiff_eq_self (mem_powerset.mp (mem_filter.mp hE).1)]
  have hu := card_filter_add_card_filter_not (s:=A.powerset) (fun D => small D X)
  rw [card_powerset] at hu
  omega

variable {W X : ℕ}

theorem point {t x : ℕ} {J : Finset ℕ} (hc : outside W (t+x) ⊆ J)
    (hs : t+x ≤ (2*X^2)^2) (hl : 0 < t+x) :
    (2:ℝ)^#(outside W (t+x)) ≤ 2 * ∑ D ∈ J.powerset.filter (fun D => small D X),
      if (∏ p ∈ D, p) ∣ t+x then (1:ℝ) else 0 := by
  let F := outside W (t+x)
  have hf : F ⊆ (t+x).primeFactors := filter_subset _ _
  have hd : (∏ p ∈ F, p) ∣ t+x :=
    (prod_dvd_prod_of_subset _ _ id hf).trans (Nat.prod_primeFactors_dvd _)
  have h := half ((Nat.le_of_dvd hl hd).trans hs)
  rw [sum_boole]
  norm_cast
  refine h.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
  intro D hD
  obtain ⟨hh,hk⟩ := mem_filter.mp hD
  have hu := mem_powerset.mp hh
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (hu.trans hc),hk⟩,
    (prod_dvd_prod_of_subset _ _ id hu).trans hd⟩

theorem Plan.moment (plan : Plan B S X) (hW : 0 < W) (hw : 2*W ≤ X) (hf : Free S W)
    {a x : ℕ} {J : Finset ℕ} (h : ∀ t ∈ Pool B S X W a,
       0 < t+x ∧ t+x ≤ (2*X^2)^2 ∧ outside W (t+x) ⊆ J)
    (hj : ∀ p ∈ J, p.Prime ∧ ¬p ∣ W) {A : ℕ} (mass : ∑ p ∈ J, (1:ℝ)/p ≤ A) :
    ∑ t ∈ Pool B S X W a, (2:ℝ)^#(outside W (t+x)) ≤
    ↑(#(Pool B S X W a)) * 2^(4*A+3) := by
  let Q := Pool B S X W a
  let U := J.powerset.filter (fun D => small D X)
  have base : ∏ p ∈ J, (1 + (2:ℝ)/p) ≤ (2:ℝ)^(4*A) := by
    have h₁ : ∑ i ∈ J, p id (fun _ => {0}) i ≤ A := by simpa [p] using mass
    simpa [CoprimeSums.Sieve.U,p,div_eq_mul_inv] using upper_product h₁
  have step : ∑ D ∈ U, ∏ p ∈ D, (2:ℝ)/p ≤ (2:ℝ)^(4*A) := by
    rw [prod_one_add] at base
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => prod_nonneg fun _ _ => by positivity)).trans base
  calc
    _ ≤ ∑ t ∈ Q, 2 * ∑ D ∈ U,
         if (∏ p ∈ D, p) ∣ t+x then (1:ℝ) else 0 :=
      sum_le_sum fun t ht => point (h t ht).2.2 (h t ht).2.1 (h t ht).1
    _ = 2 * ∑ D ∈ U, (↑(#(Q.filter fun t => (∏ p ∈ D, p) ∣ t+x)):ℝ) := by
      rw [← mul_sum,sum_comm]
      simp_rw [sum_boole]
    _ ≤ 2 * ∑ D ∈ U, 4 * (#Q:ℝ) * ∏ p ∈ D, (2:ℝ)/p := by
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun D hD => ?_) (by norm_num)
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hD
      exact plan.ratio hW hw hf a x D (fun p hp => hj p (mem_powerset.mp h₁ hp)) h₂
    _ ≤ 2 * (4 * (#Q:ℝ) * 2^(4*A)) := by rw [← mul_sum]; gcongr
    _ = _ := by rw [pow_add]; unfold Q; ring


end Screen

end PrimeWords
