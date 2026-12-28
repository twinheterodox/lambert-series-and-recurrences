module
public import Carries.Coefficient
public import Mathlib.Algebra.Ring.Periodic

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open scoped Classical
variable {X L : ℕ} {f g : ℕ → ℝ} {c : ℝ}

theorem mean_mono (h : ∀ m < X, f m ≤ g m) : mean X f ≤ mean X g :=
  div_le_div_of_nonneg_right (sum_le_sum fun m hm => h m (mem_range.mp hm)) (by positivity)

theorem mean_nonneg (h : ∀ m, 0 ≤ f m) (X : ℕ) : 0 ≤ mean X f :=
  div_nonneg (sum_nonneg fun m _ => h m) (by positivity)

theorem mean_const (hx : 0 < X) (c : ℝ) : mean X (fun _ => c) = c := by
  simp only [mean,sum_const,card_range,nsmul_eq_mul]
  rw [mul_comm, mul_div_cancel_right₀ _ (by positivity)]

theorem mean_add (X : ℕ) (f g : ℕ → ℝ) :
    mean X (fun n => f n + g n) = mean X f + mean X g := by
  rw [mean,sum_add_distrib,add_div]; rfl

theorem mean_scale (X : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    mean X (fun n => c * f n) = c * mean X f := by
  rw [mean, ← mul_sum,mul_div_assoc]; rfl

theorem mean_sum {α : Type*} (s : Finset α) (X : ℕ) (F : α → ℕ → ℝ) :
    mean X (fun n => ∑ a ∈ s, F a n) = ∑ a ∈ s, mean X (F a) := by
  simp only [mean, ← sum_div]
  rw [sum_comm]

theorem sum_blocks (L k : ℕ) (f : ℕ → ℝ) :
    ∑ m ∈ range (k*L), f m = ∑ v ∈ range k, ∑ j ∈ range L, f (v*L+j) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

theorem periodic_sum (hf : Function.Periodic f L) (k : ℕ) :
    ∑ m ∈ range (k*L), f m = (k:ℝ)*∑ j ∈ range L, f j := by
  have h (v j : ℕ) : f (v*L+j) = f j := by
    rw [add_comm, ← smul_eq_mul]
    exact hf.nsmul v j
  simp [sum_blocks, h]

theorem periodic_mean (hf : Function.Periodic f L) (hx : 0 < X) (hd : L ∣ X) :
    mean X f = mean L f := by
  obtain ⟨k,rfl⟩ := hd
  have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; simp at hx)
  rw [mean,mul_comm L,periodic_sum hf,Nat.cast_mul,mul_div_mul_left _ _ (by positivity)]
  rfl

theorem periodic_upper (hf : Function.Periodic f L) (hl : 0 < L) (hx : 0 < X)
    (hn : ∀ i, 0 ≤ f i) (hb : ∀ i, f i ≤ c) :
    mean X f ≤ mean L f + L*c/X := by
  have hh : ∑ m ∈ range X, f m =
      (X/L*L:ℕ) * mean L f + ∑ m ∈ range (X%L), f (X/L*L+m) := by
    have eq := sum_range_add f (X/L*L) (X%L)
    rw [show X/L*L+X%L = X by rw [Nat.mul_comm]; exact Nat.div_add_mod X L,periodic_sum hf] at eq
    rw [eq,Nat.cast_mul,mean]
    congr 1
    field_simp
  have ha : (↑(X/L*L:ℕ):ℝ) ≤ X := by exact_mod_cast Nat.div_mul_le_self X L
  have hb' : (X%L:ℕ) ≤ L := (Nat.mod_lt X hl).le
  have hc := (hn 0).trans (hb 0)
  have hs : ∑ m ∈ range (X%L), f (X/L*L+m) ≤ L*c :=
    (sum_le_sum (s := range (X%L)) fun j _ => hb (X/L*L+j)).trans (by
      rw [sum_const,card_range,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb') hc)
  rw [mean,hh,add_div]
  apply add_le_add _ (div_le_div_of_nonneg_right hs (by positivity))
  rw [div_le_iff₀ (by positivity), mul_comm (mean L f)]
  exact mul_le_mul_of_nonneg_right ha (mean_nonneg hn L)

end Carries
