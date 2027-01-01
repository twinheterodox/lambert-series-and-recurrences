module
public import NormalLambert.Bands

@[expose] public section
namespace NormalLambert
open Finset
open scoped Classical
noncomputable section

variable {p q Y T N : ℕ}

def hit (p n : ℕ) : ℝ := if p ∣ n then 1 else 0
def errorTerm (p n : ℕ) : ℝ := hit p n - (p:ℝ)⁻¹

lemma near_multiple (hp : 0 < p) (N : ℕ) :
    |(∑ n ∈ range N, hit p n) - N * (p:ℝ)⁻¹| ≤ 1 := by
  have h := E257.Sieve.flat N 1 p 0 hp (Nat.coprime_one_right _)
  simpa only [E257.Sieve.stat,Nat.modEq_zero_iff_dvd,mul_one,hit,div_eq_mul_inv] using h

lemma pair_hits (hp : p.Prime) (hq : q.Prime) (N : ℕ) :
    (∑ n ∈ range N, hit p n * hit q n) ≤
      N * (p:ℝ)⁻¹ * (q:ℝ)⁻¹ + 1 + (if p = q then N * (p:ℝ)⁻¹ else 0) := by
  by_cases he : p = q
  · subst q
    have hh : ∀ n, hit p n * hit p n = hit p n := by intro n;unfold hit;split <;> simp
    simp only [hh,ite_true]
    linarith [(abs_le.mp (near_multiple hp.pos N)).2,
      show (0:ℝ) ≤ N * (p:ℝ)⁻¹ * (p:ℝ)⁻¹ by positivity]
  have hc := (Nat.coprime_primes hp hq).mpr he
  have hh : ∀ n, hit p n * hit q n = hit (p*q) n := by
    intro n
    unfold hit
    simp only [show p*q ∣ n ↔ p ∣ n ∧ q ∣ n from ⟨fun h => ⟨dvd_of_mul_right_dvd h,dvd_of_mul_left_dvd h⟩,fun h => Nat.Coprime.mul_dvd_of_dvd_of_dvd hc h.1 h.2⟩]
    by_cases hp1 : p ∣ n <;> by_cases hq1 : q ∣ n <;> simp [hp1,hq1]
  simp only [hh,ite_eq_right he,add_zero]
  have hu := (abs_le.mp (near_multiple (Nat.mul_pos hp.pos hq.pos) N)).2
  rw [Nat.cast_mul,mul_inv,← mul_assoc] at hu
  linarith

lemma pair_error (hp : p.Prime) (hq : q.Prime) (N : ℕ) :
    (∑ n ∈ range N, errorTerm p n * errorTerm q n) ≤
      3 + (if p = q then N * (p:ℝ)⁻¹ else 0) := by
  simp only [errorTerm,sub_mul,mul_sub,sum_sub_distrib,← sum_mul,← mul_sum,
    sum_const,card_range,nsmul_eq_mul]
  have hi {a : ℕ} (ha : a.Prime) : (a:ℝ)⁻¹ ≤ 1 :=
    inv_le_one_of_one_le₀ (by exact_mod_cast ha.pos)
  have h1 := mul_le_mul_of_nonneg_right (abs_le.mp (near_multiple hp.pos N)).1
    (by positivity : 0 ≤ (q:ℝ)⁻¹)
  have h2 := mul_le_mul_of_nonneg_right (abs_le.mp (near_multiple hq.pos N)).1
    (by positivity : 0 ≤ (p:ℝ)⁻¹)
  linarith [pair_hits hp hq N,hi hp,hi hq]

def massBand (Y T : ℕ) := ∑ p ∈ band Y T, (p:ℝ)⁻¹
def factors (Y T n : ℕ) := (band Y T).filter fun p => p ∣ n

lemma variance (Y T N : ℕ) :
    ∑ n ∈ range N, ((factors Y T n).card - massBand Y T)^2 ≤
      3*(T:ℝ)^2 + N * massBand Y T := by
  let P := band Y T
  have he (n : ℕ) : ((factors Y T n).card:ℝ) - massBand Y T = ∑ p ∈ P, errorTerm p n := by
    simp [P,errorTerm,sum_sub_distrib,massBand,hit,factors]
  simp only [he,sq,sum_mul_sum]
  rw [sum_comm]
  have h (p : ℕ) (hp : p ∈ P) :
      (∑ n ∈ range N, ∑ q ∈ P, errorTerm p n * errorTerm q n) ≤
        P.card * (3:ℝ) + N * (p:ℝ)⁻¹ := by
    rw [sum_comm]
    refine (sum_le_sum (fun q hq => pair_error (mem_band.mp hp).1 (mem_band.mp hq).1 N)).trans ?_
    change p ∈ band Y T at hp
    simp [sum_add_distrib,hp,P]
  apply (sum_le_sum h).trans
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
  have hc : (P.card:ℝ) ≤ T := by exact_mod_cast band_card Y T
  exact add_le_add_left (by nlinarith [sq_le_sq₀ (by positivity) (by positivity) |>.mpr hc]) _

def scarce (Y T N a : ℕ) := (range N).filter fun v => (factors Y T v).card < a

lemma scarce_cost {a : ℕ} (ha : 2*(a:ℝ) ≤ massBand Y T) (N : ℕ) :
    (scarce Y T N a).card * (massBand Y T / 2)^2 ≤
      3*(T:ℝ)^2 + N * massBand Y T := by
  rw [← nsmul_eq_mul,← sum_const]
  refine le_trans ?_ (variance Y T N)
  refine (sum_le_sum (g:=fun n => ((factors Y T n).card - massBand Y T)^2)
    fun n hn => ?_).trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _))
  have h : ((factors Y T n).card:ℝ) < a := by exact_mod_cast (mem_filter.mp hn).2
  rw [← neg_sq (((factors Y T n).card:ℝ) - _)]
  exact pow_le_pow_left₀ (by linarith [Nat.cast_nonneg (α:=ℝ) a]) (by linarith) _

lemma scarce_small {a : ℕ} {ε : ℝ} (ht : 1 ≤ T)
    (ha : 2*(a:ℝ) ≤ massBand Y T) (hl : 1 ≤ massBand Y T)
    (hm : 20 ≤ ε * massBand Y T) :
    ((scarce Y T (2*T^8) a).card:ℝ) ≤ ε*T^8 := by
  have ht' : 1 ≤ (T:ℝ) := by exact_mod_cast ht
  have h := scarce_cost ha (2*T^8)
  push_cast at h
  have h1 := pow_le_pow_right₀ ht' (by decide : 2 ≤ 8)
  have h2 := mul_le_mul_of_nonneg_left hl (by positivity : (0:ℝ) ≤ (T:ℝ)^8)
  have h3 := mul_le_mul_of_nonneg_left hm
    (show (0:ℝ) ≤ (T:ℝ)^8 * massBand Y T from mul_nonneg (by positivity) (by linarith))
  apply le_of_mul_le_mul_right _ (show 0 < (massBand Y T / 2)^2 by
    exact sq_pos_of_pos (by linarith))
  linarith only [h,h1,h2,h3]

def eligible (Y T a o : ℕ) :=
  (range (T^8)).filter fun n => T^7 ≤ n ∧ a ≤ (factors Y T (n+1+o)).card

lemma eligible_missing {a o : ℕ} (ho : o < T^8) :
    (range (T^8) \ eligible Y T a o).card ≤ T^7 + (scarce Y T (2*T^8) a).card := by
  let U := range (T^8) \ eligible Y T a o
  have h : (U.filter fun n => n < T^7).card ≤ T^7 := by
    simpa using card_le_card (show (U.filter fun n => n < T^7) ⊆ range (T^7) from
      fun n hn => mem_range.mpr (mem_filter.mp hn).2)
  have hg : (U.filter fun n => ¬ n < T^7).card ≤ (scarce Y T (2*T^8) a).card := by
    apply card_le_card_of_injOn (fun n => n+1+o) _ (by intro i _ j _ h;dsimp at h;omega)
    intro n hn
    obtain ⟨hn,hg⟩ := mem_filter.mp hn
    obtain ⟨hr,hu⟩ := mem_sdiff.mp hn
    have hn' := mem_range.mp hr
    exact mem_filter.mpr ⟨mem_range.mpr (by dsimp;omega),
      lt_of_not_ge (fun e => hu (mem_filter.mpr ⟨hr,by omega,e⟩))⟩
  simpa only [card_filter_add_card_filter_not] using Nat.add_le_add h hg

end
end NormalLambert
