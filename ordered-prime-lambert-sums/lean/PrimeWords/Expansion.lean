module

public import PrimeWords.Layers

@[expose] public section
noncomputable section
namespace PrimeWords
open Finset


def lambert (b : ℕ) (f : ℕ → ℤ) : ℝ :=
  ∑' m : ℕ, (f m:ℝ) / ((b:ℝ)^m-1)

def cell (b : ℕ) (f : ℕ → ℤ) (i m : ℕ) : ℝ :=
  if m ∣ i+1 then (f m:ℝ) / (b:ℝ)^(i+1) else 0

variable {b C : ℕ} {f : ℕ → ℤ}

theorem cell_sum (hb : 2 ≤ b) (f : ℕ → ℤ) (m : ℕ) :
    HasSum (fun i => cell b f i m) ((f m:ℝ) / ((b:ℝ)^m-1)) := by
  by_cases hm : m = 0
  · subst m
    simp [cell]
  let D := (b:ℝ)^m
  have hD : 1 < D := one_lt_pow₀ (by exact_mod_cast (show 1 < b from hb)) hm
  let g (k : ℕ) := m*(k+1)-1
  have ge (k) : g k + 1 = m*(k+1) := Nat.sub_add_cancel (by
    exact Nat.mul_pos (Nat.pos_of_ne_zero hm) (by omega))
  have hi : Function.Injective g := by
    intro k l h
    apply Nat.succ.inj
    apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hm)
    rw [← ge,← ge,h]
  have ht (i) (hx : i ∉ Set.range g) : cell b f i m = 0 := by
    apply ite_eq_right
    rintro ⟨k,hk⟩
    cases k with
    | zero => simp at hk
    | succ k => exact hx ⟨k,by unfold g;omega⟩
  apply (hi.hasSum_iff (f:=fun i => cell b f i m) ht).mp
  have hn : D ≠ 0 := by linarith
  have hs := (hasSum_geometric_of_lt_one (by positivity : 0 ≤ D⁻¹)
    (inv_lt_one_of_one_lt₀ hD)).mul_left ((f m:ℝ)/D)
  have he : ((f m:ℝ)/D)*(1-D⁻¹)⁻¹ = (f m:ℝ) / (D-1) := by
    have hz : D-1 ≠ 0 := by linarith
    rw [show 1-D⁻¹=(D-1)/D by field_simp,inv_div]
    field_simp
  rw [he] at hs
  apply hs.congr_fun
  intro k
  rw [Function.comp_apply,cell,ge,ite_eq_left (dvd_mul_right ..),pow_mul,pow_succ,inv_pow]
  change (f m:ℝ)/(D^k*D) = _ / D * (D^k)⁻¹
  field_simp

theorem cells_summable (hb : 2 ≤ b) (h : ∀ m, |f m| ≤ C) :
    Summable (Function.uncurry (cell b f)) := by
  let G (i m : ℕ) := if m ∈ range (i+2) then (C:ℝ)*(1/2)^(i+1) else 0
  have hg : Summable (Function.uncurry G) := by
    apply (summable_prod_of_nonneg (by
      rintro ⟨i,m⟩;change 0 ≤ G i m;unfold G;split <;> positivity)).mpr
    have ht (i m : ℕ) (hm : m ∉ range (i+2)) : G i m = 0 := ite_eq_right hm
    refine ⟨fun i => summable_of_ne_finset_zero (ht i),?_⟩
    apply (((summable_nat_add_iff 1).mpr (price_sum 1).summable).mul_left (C:ℝ)).congr
    intro i
    change _ = ∑' m, G i m
    rw [tsum_eq_sum (ht i),sum_congr (s₂:=range (i+2)) (g:=fun _ => (C:ℝ)*(1/2)^(i+1))
      rfl (fun _ hm => ite_eq_left hm),sum_const,card_range,nsmul_eq_mul]
    push_cast
    ring
  apply hg.of_norm_bounded
  rintro ⟨i,m⟩
  simp only [Function.uncurry_apply_pair,cell,G,Real.norm_eq_abs]
  split
  next hd =>
    have hl := Nat.le_of_dvd (by omega : 0 < i+1) hd
    rw [ite_eq_left (mem_range.mpr (by omega : m < i+2)),abs_div,div_eq_mul_inv,
      abs_of_pos (by positivity : 0 < (b:ℝ)^(i+1)),← inv_pow]
    apply mul_le_mul (by exact_mod_cast h m) _ (by positivity) (by positivity)
    rw [one_div]
    exact pow_le_pow_left₀ (by positivity) (inv_anti₀ (by norm_num) (by exact_mod_cast hb)) _
  rw [abs_zero]
  split <;> positivity

theorem cell_row (b : ℕ) (f : ℕ → ℤ) (i : ℕ) :
    ∑' m, cell b f i m = (contribution f (i+1):ℝ) / (b:ℝ)^(i+1) := by
  have hd (m : ℕ) (hm : m ∉ (i+1).divisors) : cell b f i m = 0 :=
    ite_eq_right (fun h => hm (Nat.mem_divisors.mpr ⟨h,by omega⟩))
  rw [tsum_eq_sum hd,contribution,Int.cast_sum,sum_div]
  exact sum_congr rfl fun _ hm => ite_eq_left (Nat.mem_divisors.mp hm).1

theorem expansion (hb : 2 ≤ b) (h : ∀ m, |f m| ≤ C) :
    Summable (fun m : ℕ => (f m:ℝ) / ((b:ℝ)^m-1)) ∧
    HasSum (fun i => (contribution f (i+1):ℝ) / (b:ℝ)^(i+1)) (lambert b f) := by
  have hs := cells_summable hb h
  have he := hs.tsum_comm
  have h1 (m : ℕ) := (cell_sum hb f m).tsum_eq
  simp_rw [h1,cell_row] at he
  refine ⟨hs.prod_symm.prod.congr h1,?_⟩
  unfold lambert
  rw [he]
  exact (hs.prod.congr (cell_row b f)).hasSum

end PrimeWords
