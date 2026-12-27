module
public import Subsum.Failure

@[expose] public section

noncomputable section
namespace Subsum
open Finset

open scoped Classical

def hits (A : Finset ℕ) (l : ℕ) := A.filter fun d => d ∣ l

theorem one_w {d : ℕ} (hd : 0 < d) :
    HasSum (fun l : ℕ => if d ∣ l+1 then u (l+1) else 0) (w d) := by
  let g := fun j : ℕ => d-1 + j*d
  have inj : Function.Injective g := fun _ _ h => Nat.eq_of_mul_eq_mul_right hd (Nat.add_left_cancel h)
  have eq : ∀ l, d ∣ l+1 ↔ ∃ j, g j = l := by
    intro l
    constructor
    · rintro ⟨_|j,h⟩
      · simp at h
      · rw [Nat.mul_succ,mul_comm] at h
        exact ⟨j,by unfold g; omega⟩
    · rintro ⟨j,rfl⟩
      exact ⟨j+1,by rw [Nat.mul_succ,mul_comm]; unfold g; omega⟩
  apply (inj.hasSum_iff ?_).mp
  · have hs : u d * (1 - u d)⁻¹ = w d := by
      have ht : (1:ℝ) < 2^d := one_lt_pow₀ (by norm_num) hd.ne'
      unfold u w
      field_simp
    rw [← hs]
    have hu : u d < 1 := (anti (show 1 ≤ d from hd)).trans_lt (by norm_num [u])
    apply HasSum.congr_fun ((hasSum_geometric_of_lt_one (up d).le hu).mul_left (u d))
    intro j
    have hg : g j+1 = d+j*d := by unfold g; omega
    rw [Function.comp_apply,ite_eq_left ((eq _).mpr ⟨j,rfl⟩),hg,uadd,mul_comm j]
    simp only [u,pow_mul,div_pow,one_pow]
  · intro l hl
    exact ite_eq_right fun h => hl ((eq l).mp h)

theorem expansion {A : Finset ℕ} (ha : ∀ d ∈ A, 0 < d) :
    HasSum (fun l : ℕ => (#(hits A (l+1)):ℝ) * u (l+1)) (amount A) := by
  refine (hasSum_sum (s:=A) (f:=fun d l => if d ∣ l+1 then u (l+1) else 0)
    (a:=w) (fun d hd => one_w (ha d hd))).congr_fun ?_
  intro l
  simp [hits,← sum_filter]

theorem read_sum {A : Finset ℕ} (ha : ∀ d ∈ A, 0 < d) (y : ℕ) :
    ∃ r : ℕ, HasSum (fun j => (#(hits A (y+(j+1))):ℝ) * u (j+1))
      (2^y * amount A - r) := by
  have h := ((hasSum_nat_add_iff' y).mpr (expansion ha)).mul_left (2^y)
  refine ⟨∑ i ∈ range y, #(hits A (i+1)) * 2^(y-(i+1)),?_⟩
  rw [mul_sub] at h
  have he : (2:ℝ)^y * (∑ i ∈ range y, (#(hits A (i+1)):ℝ) * u (i+1)) =
      ↑(∑ i ∈ range y, #(hits A (i+1)) * 2^(y-(i+1))) := by
    rw [mul_sum,Nat.cast_sum]
    refine sum_congr rfl fun i hi => ?_
    push_cast
    have ht : (2:ℝ)^y = 2^(y-(i+1))*2^(i+1) := by
      rw [← pow_add,Nat.sub_add_cancel (mem_range.mp hi)]
    rw [ht,u]
    field_simp
  rw [he] at h
  refine h.congr_fun fun j => ?_
  rw [show j+y+1=y+(j+1) by omega,uadd y,show u y = 1/2^y from rfl]
  field_simp

end Subsum
