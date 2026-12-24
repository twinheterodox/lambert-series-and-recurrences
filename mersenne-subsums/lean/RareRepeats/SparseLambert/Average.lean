module

public import RareRepeats.SparseLambert.Kernel

@[expose] public section
noncomputable section
namespace SparseLambert
open Finset

theorem period (b e M x : ℕ) (hb : 2 ≤ b) (he : 0 < e) :
    ∑ j ∈ range (e/e.gcd M), kernel b e (x + M*j) ≤ kernel b (e.gcd M) x := by
  let g := e.gcd M
  let q := e/g
  let v := fun j => ((x+M*j)%e)/g
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ he
  have hq : q*g = e := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have hu : ∀ j, x%g+g*v j = (x+M*j)%e := by
    intro j
    have hh := Nat.mod_add_div ((x+M*j)%e) g
    rw [Nat.mod_mod_of_dvd _ (Nat.gcd_dvd_left ..), Nat.add_mod,
      Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.gcd_dvd_right ..) j),
      add_zero,Nat.mod_mod] at hh
    exact hh
  have hinj : Set.InjOn v (range q : Set ℕ) := by
    intro i hi j hj hv
    have h : x+M*i ≡ x+M*j [MOD e] := by unfold Nat.ModEq; rw [← hu, ← hu j, hv]
    have hh : i % q = j % q :=
      Nat.ModEq.cancel_left_div_gcd he (Nat.ModEq.add_left_cancel (Nat.ModEq.refl _) h)
    rwa [Nat.mod_eq_of_lt (mem_range.mp hi),Nat.mod_eq_of_lt (mem_range.mp hj)] at hh
  have hpos : (0:ℝ) < (b:ℝ)^e-1 := by linarith [power b e hb he]
  have hpos' : (0:ℝ) < (b:ℝ)^g-1 := by linarith [power b g hb hg]
  calc
    _ ≤ ∑ i ∈ range q, (b:ℝ)^(x%g+g*i) / ((b:ℝ)^e-1) := by
      refine sum_le_sum_of_injOn v hinj ?_ (fun j _ => by rw [hu]; exact le_rfl)
        (fun _ _ _ => by positivity)
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      rw [mem_range, Nat.div_lt_iff_lt_mul hg, hq]
      exact Nat.mod_lt _ he
    _ = kernel b g x := by
      simp_rw [pow_add,pow_mul,div_eq_mul_inv]
      rw [← sum_mul,← div_eq_mul_inv,← mul_sum,kernel,div_eq_div_iff hpos.ne' hpos'.ne',mul_assoc,geom_sum_mul,
        ← pow_mul,mul_comm g q,hq]

theorem periods (b e M x t : ℕ) (hb : 2 ≤ b) (he : 0 < e) :
    ∑ j ∈ range (t*(e/e.gcd M)), kernel b e (x + M*j) ≤ (t:ℝ)*kernel b (e.gcd M) x := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Nat.succ_mul, sum_range_add,Nat.cast_succ,add_mul,one_mul]
    apply add_le_add ih
    have h := period b e M (x + M*(t*(e/e.gcd M))) hb he
    have hh : kernel b (e.gcd M) (x + M*(t*(e/e.gcd M))) = kernel b (e.gcd M) x := by
      rw [kernel,kernel,Nat.add_mod,
        Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.gcd_dvd_right ..) _),
        add_zero,Nat.mod_mod]
    rw [hh] at h
    simpa only [mul_add, add_assoc] using h

end SparseLambert
