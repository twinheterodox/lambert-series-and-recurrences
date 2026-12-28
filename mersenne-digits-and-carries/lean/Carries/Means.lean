module
public import Carries.Diverges
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

@[expose] public section
noncomputable section
namespace Carries
open Filter Topology Finset
open scoped Classical

variable {L X p : ℕ} {f g : ℕ → ℂ}
def avg (X : ℕ) (f : ℕ → ℂ) := (∑ i ∈ range X, f i)/(X:ℂ)

lemma avg_bound (X) (f : ℕ → ℂ) : ‖avg X f‖ ≤ mean X (fun i => ‖f i‖) := by
  rw [avg,norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)

lemma avg_sub (X) (f g : ℕ → ℂ) :
    avg X f - avg X g = avg X (fun i => f i - g i) := by
  rw [avg,avg,avg,sum_sub_distrib,sub_div]

lemma avg_const (hx : 0 < X) (z : ℂ) : avg X (fun _ => z) = z := by
  rw [avg,sum_const,card_range,nsmul_eq_mul,mul_div_cancel_left₀ _ (by exact_mod_cast hx.ne')]

lemma avg_blocks (L k : ℕ) (f : ℕ → ℂ) :
    ∑ m ∈ range (k*L), f m = ∑ v ∈ range k, ∑ j ∈ range L, f (v*L+j) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]

lemma blocks_periodic (hf : Function.Periodic f L) (k) :
    ∑ m ∈ range (k*L), f m = (k:ℂ) * ∑ j ∈ range L, f j := by
  have he (v j) : f (v*L+j) = f j := by rw [Nat.add_comm]; exact hf.nat_mul v j
  simp [avg_blocks,he]

lemma avg_periodic (hf : Function.Periodic f L) (hx : 0 < X) (hd : L ∣ X) :
    avg X f = avg L f := by
  obtain ⟨k,rfl⟩ := hd
  have hk : (k:ℂ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mul_pos_left hx).ne'
  rw [avg,mul_comm L,blocks_periodic hf,Nat.cast_mul,mul_div_mul_left _ _ hk]
  rfl

lemma unit_sum (hf : ∀ i, ‖f i‖ = 1) (N : ℕ) :
    ‖∑ i ∈ range N, f i‖ ≤ (N:ℝ) := (norm_sum_le _ _).trans_eq (by simp [hf])

lemma avg_fragment (hf : Function.Periodic f L) (hl : 0 < L) (hx : 0 < X)
    (hn : ∀ i, ‖f i‖ = 1) :
    ‖avg X f‖ ≤ ‖avg L f‖ + L/(X:ℝ) := by
  have he : ∑ m ∈ range X, f m =
      (↑(X/L*L:ℕ):ℂ) * avg L f + ∑ m ∈ range (X%L), f (X/L*L+m) := by
    have hh := sum_range_add f (X/L*L) (X%L)
    rw [show X/L*L+X%L = X by rw [Nat.mul_comm]; exact Nat.div_add_mod X L,
      blocks_periodic hf] at hh
    rw [hh,Nat.cast_mul,avg]
    have hl' : (L:ℂ) ≠ 0 := by exact_mod_cast hl.ne'
    field_simp
  rw [avg,he,norm_div,Complex.norm_natCast]
  apply (div_le_div_of_nonneg_right (norm_add_le _ _) (by positivity : 0 ≤ (X:ℝ))).trans
  rw [add_div,norm_mul,Complex.norm_natCast]
  apply add_le_add
  · rw [div_le_iff₀ (by positivity),mul_comm ‖avg L f‖]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.div_mul_le_self X L) (norm_nonneg _)
  exact div_le_div_of_nonneg_right ((unit_sum (f := fun m => f (X/L*L+m))
    (fun _ => hn _) _).trans (by exact_mod_cast (Nat.mod_lt X hl).le)) (by positivity)

lemma sample_perm {R : Type*} [AddCommMonoid R] {g : ℕ → R}
    (hg : Function.Periodic g p) (hp : 0 < p)
    (hc : p.Coprime L) (j) :
    ∑ v ∈ range p, g (v*L+j) = ∑ i ∈ range p, g i := by
  let e := fun v => (v*L+j)%p
  have hm : Set.MapsTo e (↑(range p)) (↑(range p)) :=
    fun _ _ => mem_range.mpr (Nat.mod_lt _ hp)
  have hi : Set.InjOn e ↑(range p) := by
    intro x hx y hy h
    have he : x*L+j ≡ y*L+j [MOD p] := h
    rw [Nat.add_comm,Nat.add_comm (y*L),Nat.mul_comm x,Nat.mul_comm y] at he
    exact (Nat.ModEq.cancel_left_of_coprime hc (Nat.ModEq.add_left_cancel' _ he)).eq_of_lt_of_lt
      (mem_range.mp hx) (mem_range.mp hy)
  exact sum_nbij e (fun _ h => hm h) hi (surjOn_of_injOn_of_card_le _ hm hi le_rfl)
    (fun _ _ => (hg.map_mod_nat _).symm)

lemma independent (hf : Function.Periodic f L) (hg : Function.Periodic g p) (hp : 0 < p)
    (hc : p.Coprime L) : avg (p*L) (fun m => f m*g m) = avg L f * avg p g := by
  have he (v j) : f (v*L+j) = f j := by rw [Nat.add_comm]; exact hf.nat_mul v j
  rw [avg,avg,avg,avg_blocks,sum_comm,Nat.cast_mul]
  simp only [he,← mul_sum,sample_perm hg hp hc,← sum_mul]
  ring

end Carries
