module

public import RareRepeats.LambertVariation.Certificate

@[expose] public section
noncomputable section
namespace LambertVariation.Sieve
open Finset Real
open scoped Classical

abbrev Rules := ℕ → Finset ℕ

def Fit (A : Rules) (S : Finset ℕ) :=
  ∀ p ∈ S, Nat.Prime p ∧ A p ⊆ range p ∧ 2*(A p).card ≤ p

def allow (A : Rules) (S : Finset ℕ) : Weight := fun n => mark (∀ p ∈ S, n%p ∉ A p)
def rate (A : Rules) (p : ℕ) := ((A p).card:ℝ)/p
def vol (A : Rules) (S : Finset ℕ) := ∏ p ∈ S, (1-rate A p)
def bulk (A : Rules) (S : Finset ℕ) := ∏ p ∈ S, (1+2*rate A p)
def cost (A : Rules) (S : Finset ℕ) := 1 + ∑ p ∈ S, ((A p).card:ℝ)

structure Bounds (A : Rules) (S : Finset ℕ) (B ε : ℝ) where
  u : Weight
  l : Weight
  x : ℝ
  y : ℝ
  high : ∀ n, allow A S n ≤ u n
  low : ∀ n, l n ≤ allow A S n
  upper : Cert S u x B
  lower : Cert S l y B
  above : |x-vol A S| ≤ ε
  below : |y-vol A S| ≤ ε

variable {A : Rules} {S T : Finset ℕ} {p : ℕ} {B ε F δ : ℝ}

theorem rate_nn (A : Rules) (p : ℕ) : 0 ≤ rate A p := by unfold rate; positivity

theorem Fit.primes (h : Fit A S) : ∀ p ∈ S, Nat.Prime p := fun _ hp => (h _ hp).1

theorem Fit.sub (h : Fit A S) (hs : T ⊆ S) : Fit A T := fun p hp => h p (hs hp)

theorem Fit.rate_le (h : Fit A S) (hp : p ∈ S) : rate A p ≤ 1/2 := by
  have h0 := (h p hp).1.pos
  apply (div_le_iff₀ (by positivity : 0 < (p:ℝ))).mpr
  have : (2:ℝ) * (A p).card ≤ p := by exact_mod_cast (h p hp).2.2
  linarith

theorem Fit.vol_pos (h : Fit A S) : 0 < vol A S := prod_pos fun p hp => by
  linarith [h.rate_le hp]

theorem Fit.vol_le (h : Fit A S) : vol A S ≤ 1 :=
  prod_le_one₀ (fun p hp => by linarith [h.rate_le hp]) fun p _ => sub_le_self _ (rate_nn _ _)

theorem one_bulk (A : Rules) (S : Finset ℕ) : 1 ≤ bulk A S :=
  one_le_prod₀ fun p _ => le_add_of_nonneg_right (mul_nonneg (by norm_num) (rate_nn _ _))

theorem one_cost (A : Rules) (S : Finset ℕ) : 1 ≤ cost A S :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => by positivity)

theorem cost_step (hp : p ∉ S) (A : Rules) (k : ℕ) :
    cost A S^(k+1)+(A p).card*cost A S^k ≤ cost A (insert p S)^(k+1) := by
  have he : cost A (insert p S) = cost A S + (A p).card := by
    rw [cost,cost,sum_insert hp];ring
  have h := zero_le_one.trans (one_cost A S)
  have ht := pow_le_pow_left₀ h (le_add_of_nonneg_right (Nat.cast_nonneg (α:=ℝ) (A p).card)) k
  rw [he,pow_succ,pow_succ,mul_comm _ (cost A S),← add_mul,mul_comm (_^k) (cost A S + _)]
  exact mul_le_mul_of_nonneg_left ht (by positivity)

theorem error_step {x y : ℝ} (hp : p ∉ S) (k : ℕ)
    (hx : |x-vol A S| ≤ bulk A S * (1/2)^(k+1))
    (hy : |y-vol A S| ≤ bulk A S * (1/2)^k) :
    |x-rate A p*y-vol A (insert p S)| ≤ bulk A (insert p S) * (1/2)^(k+1) := by
  have he : vol A (insert p S) = (1-rate A p)*vol A S := prod_insert hp
  have he' : bulk A (insert p S) = (1+2*rate A p)*bulk A S := prod_insert hp
  rw [he,he',show x-rate A p*y-(1-rate A p)*vol A S =
    x-vol A S-rate A p*(y-vol A S) by ring]
  refine (abs_sub ..).trans ?_
  rw [abs_mul,abs_of_nonneg (rate_nn _ _)]
  refine (add_le_add hx (mul_le_mul_of_nonneg_left hy (rate_nn _ _))).trans_eq ?_
  rw [pow_succ];ring

theorem allow_insert (h : Fit A (insert p S)) (n : ℕ) :
    allow A (insert p S) n = allow A S n - hit p (A p) n * allow A S n := by
  rw [hit_eq (h p (mem_insert_self ..)).2.1]
  by_cases hn : n%p ∈ A p
  · rw [mark_yes hn,one_mul,sub_self]
    exact mark_no (fun h => h p (mem_insert_self ..) hn)
  · rw [mark_no hn,zero_mul,sub_zero]
    simp [allow,hn]

theorem approximate (h : Fit A S) (k : ℕ) :
    Nonempty (Bounds A S (cost A S^k) (bulk A S * (1/2)^k)) := by
  induction S using Finset.induction_on generalizing k with
  | empty =>
    refine ⟨⟨1,1,1,1,?_,?_,?_,?_,?_,?_⟩⟩ <;>
      simp [allow,cost,vol,bulk,mark,Cert.one]
  | @insert p S hp ih =>
    have hd : Disjoint {p} S := disjoint_singleton_left.mpr hp
    have hs := h.sub (subset_insert p S)
    cases k with
    | zero =>
      have ht := h.vol_pos
      have hv := h.vol_le
      have hb := one_bulk A (insert p S)
      rw [pow_zero,pow_zero,mul_one]
      refine ⟨⟨1,0,1,0,?_,?_,Cert.one _,(Cert.zero _).weaken (Subset.refl _) zero_le_one,?_,?_⟩⟩
      · intro n; simp only [allow,mark,Pi.one_apply]; split <;> norm_num
      · intro n; exact mark_nn _
      · rw [abs_le]; constructor <;> linarith
      · rw [abs_le]; constructor <;> linarith
    | succ k =>
      obtain ⟨R⟩ := ih hs (k+1)
      obtain ⟨D⟩ := ih hs k
      have H := Cert.hit (h p (mem_insert_self ..)).1 (A p)
      have hc := zero_le_one.trans (one_cost A S)
      have ha : 0 ≤ cost A S^k := by positivity
      have hcu := H.mul D.upper hd ha hs.primes
      have hcl := H.mul D.lower hd ha hs.primes
      rw [singleton_union] at hcu hcl
      have hn (n : ℕ) : 0 ≤ hit p (A p) n := sum_nonneg fun _ _ => mark_nn _
      refine ⟨⟨R.u - hit p (A p)*D.l,R.l - hit p (A p)*D.u,
        R.x-rate A p*D.y,R.y-rate A p*D.x,?_,?_,?_,?_,
        error_step hp k R.above D.below,error_step hp k R.below D.above⟩⟩
      · intro n
        rw [allow_insert h]
        exact sub_le_sub (R.high n) (mul_le_mul_of_nonneg_left (D.low n) (hn n))
      · intro n
        rw [allow_insert h]
        exact sub_le_sub (R.low n) (mul_le_mul_of_nonneg_left (D.high n) (hn n))
      · exact ((R.upper.weaken (subset_insert p S) le_rfl).sub hcl).weaken
          (Subset.refl _) (cost_step hp A k)
      · exact ((R.lower.weaken (subset_insert p S) le_rfl).sub hcu).weaken
          (Subset.refl _) (cost_step hp A k)

end LambertVariation.Sieve
