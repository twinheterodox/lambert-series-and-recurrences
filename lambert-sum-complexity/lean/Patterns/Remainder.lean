module
public import Patterns.Charges

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

/- Adapted from C. M. Hong's Lean certificate for Erdős Problem 257,
   https://doi.org/10.5281/zenodo.25645461 (CC BY 4.0), with a common
   sample, variable marker depth, and simultaneous independent bits. -/
namespace Signal
open E257 Sieve Real Grid.Draw
open scoped Classical
variable {A : Set ℕ} {a b n t D Z k P H L K : ℕ}
open CRT Prism
variable {s l M W₀ r₀ X j Q : ℕ}
variable {B : Bundle K H s l M Z W₀ r₀ (s/2)} {σ : B.Idx → Bool}
variable {g : Game A a t L X B σ} {z : ℕ} {T : ℝ}
namespace Trial
variable (d : Trial g T)

def term (b : ℕ) (i : B.Idx) (z : ℕ) :=
  if σ i = true then (F A (d.m i z+L):ℝ)*(1/(b:ℝ))^(L-K) else 0

def rest (b : ℕ) (i : B.Idx) (z : ℕ) := E257.T A b (d.m i z+K) - d.term b i z

theorem series (hb : 2 ≤ b) (i : B.Idx) (z : ℕ) :
    HasSum (fun n : ℕ => d.blank i (K+1+n) z * (1/(b:ℝ))^(n+1)) (d.rest b i z) := by
  unfold rest
  refine ((tail_series A hb (d.m i z+K)).sub (hasSum_ite_eq (L-K-1) (d.term b i z))).congr_fun ?_
  intro n
  have he : d.m i z+K+n+1 = d.m i z+(K+1+n) := by omega
  have hl := g.low
  rw [he]
  by_cases hn : n = L-K-1
  · rw [ite_eq_left hn,show K+1+n=L by omega,show n+1=L-K by omega]
    cases hi : σ i <;> simp [blank,hi,term]
  · simp [hn,blank,show K+1+n ≠ L by omega]

theorem nonneg (hb : 2 ≤ b) (i : B.Idx) (z : ℕ) : 0 ≤ d.rest b i z := by
  rw [← (d.series hb i z).tsum_eq]
  refine tsum_nonneg fun n => mul_nonneg ?_ (by positivity)
  unfold blank; split
  · exact le_rfl
  · exact (F_bound A _).1

theorem remainder (h : Space g T) (hl : Late g) (hb : 2 ≤ b) (i : B.Idx) :
    ∑ z ∈ d.S, d.rest b i z ≤ Grid.Draw.price 0 (rows B) K * (1+mass b) * d.S.card := by
  have h₁ := hasSum_sum (f:=fun z n => d.blank i (K+1+n) z * (1/(b:ℝ))^(n+1))
    (a:=fun z => d.rest b i z) (s:=d.S) (fun z _ => d.series hb i z)
  have ht : HasSum (fun n : ℕ => coeff n * (1/(b:ℝ))^n) (1+mass b) := by
    rw [← hasSum_nat_add_iff' 1,sum_range_one]
    simp only [coeff,Nat.cast_zero,zero_add,one_pow,zero_div,exp_zero,one_mul,pow_zero,
      add_sub_cancel_left]
    exact (summable_tailWeight hb).hasSum
  have h₂ := (ht.mul_left (Grid.Draw.price 0 (rows B) K)).mul_right (d.S.card:ℝ)
  refine hasSum_le (fun n => ?_) h₁ h₂
  rw [← sum_mul]
  have hr : 1/(b:ℝ) ≤ 1 := one_div_le_one_div_of_le zero_lt_one
    (by exact_mod_cast (by omega : 1 ≤ b)) |>.trans (by norm_num)
  refine le_trans (mul_le_mul (d.all_mean h i (n:=n) rfl hl)
    (pow_le_pow_of_le_one (by positivity : 0 ≤ 1/(b:ℝ)) hr (Nat.le_succ n)) (by positivity)
    (by unfold Grid.Draw.price coeff; positivity)) ?_
  exact le_of_eq (by ac_rfl)

theorem power_tau (hs : Squarefree n) : tau n = 2^Ω n := by
  have hc := congrArg Multiset.card (Nat.divisors_filter_squarefree hs.ne_zero)
  rw [Nat.divisors_filter_squarefree_of_squarefree hs,Multiset.card_map,
    Nat.factors_eq,card_val,card_val,card_powerset] at hc
  change n.divisors.card = 2^n.primeFactorsList.toFinset.card at hc
  rw [Nat.toFinset_factors] at hc
  rw [tau,hc,omega_sf hs]
  push_cast; rfl

theorem legal (h : Space g T) (hc : Shield B) (hz : z ∈ d.goodSet)
    (i : B.Idx) (hj : 1 ≤ j) (hj' : j ≤ H) (hp : tau (d.q i j z) ≤ 2^P) :
    Squarefree (d.q i j z) ∧ Legal X P (d.q i j z) := by
  obtain ⟨hz,hcl⟩ := mem_filter.mp hz
  have hs : Squarefree (d.q i j z) :=
    (hcl (i,j) (mem_product.mpr ⟨mem_univ _,mem_Icc.mpr ⟨hj,hj'⟩⟩)).1
  rw [power_tau hs] at hp
  exact ⟨hs,Nat.pos_of_ne_zero hs.ne_zero,(pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp hp,
    fun p hpr hd => Nat.cast_lt (α:=ℝ) |>.mp (h.far.trans_lt (d.is_rough h hc i hj hj' hz p hpr hd))⟩

end Trial
end Signal

end Patterns
