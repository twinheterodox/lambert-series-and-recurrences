module

public import PrimeWords.Families

@[expose] public section
noncomputable section
namespace PrimeWords
open Finset

namespace Example
open Filter Topology
open scoped Classical

def V (S : Finset ℕ) := ∏ p ∈ S, (1-1/(p:ℝ))

def free (d : ℕ) (S : Finset ℕ) (n : ℕ) : ℝ :=
  if d ∣ n ∧ ∀ p ∈ S, ¬p ∣ n then 1 else 0

def mean (f : ℕ → ℝ) (X : ℕ) := (∑ n ∈ Icc 1 X, f n)/(X:ℝ)

theorem multiples {d : ℕ} (hd : 0 < d) (X : ℕ) :
    ∑ n ∈ Icc 1 X, free d ∅ n = ((X/d:ℕ):ℝ) := by
  have eq : ((Icc 1 X).filter fun n => d ∣ n) = (Icc 1 (X/d)).image (fun i => i*d) := by
    ext n
    rw [mem_filter,mem_Icc,mem_image]
    constructor
    · rintro ⟨⟨hp,hx⟩,hn⟩
      exact ⟨n/d,mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hp hn) hd,
        (Nat.le_div_iff_mul_le hd).mpr (by rwa [Nat.div_mul_cancel hn])⟩,Nat.div_mul_cancel hn⟩
    rintro ⟨i,hi,rfl⟩
    obtain ⟨hp,hl⟩ := mem_Icc.mp hi
    exact ⟨⟨Nat.mul_pos hp hd,(Nat.le_div_iff_mul_le hd).mp hl⟩,dvd_mul_left ..⟩
  have hi : Function.Injective (fun i => i*d) := fun _ _ he => Nat.eq_of_mul_eq_mul_right hd he
  simp only [free,notMem_empty,IsEmpty.forall_iff,implies_true,and_true]
  rw [← sum_filter,eq,sum_const,card_image_of_injective _ hi,Nat.card_Icc]
  simp

theorem free_zero {d : ℕ} (hd : 0 < d) :
    Tendsto (mean (free d ∅)) atTop (𝓝 (1/(d:ℝ))) := by
  have lower : Tendsto (fun X : ℕ => 1/(d:ℝ)-1/(X:ℝ)) atTop (𝓝 (1/(d:ℝ))) := by
    simpa using (tendsto_const_nhds (x:=(1/(d:ℝ)))).sub tendsto_one_div_atTop_nhds_zero_nat
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lower tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with X hX
    rw [mean,multiples hd]
    have ht : (X:ℝ) < d*((↑(X/d:ℕ):ℝ)+1) := by exact_mod_cast Nat.lt_mul_div_succ X hd
    field_simp
    linarith
  filter_upwards [eventually_gt_atTop 0] with X hX
  rw [mean,multiples hd]
  have ht : (d:ℝ)*↑(X/d:ℕ) ≤ X := by exact_mod_cast Nat.mul_div_le X d
  field_simp
  linarith

theorem free_density {S : Finset ℕ} (hs : ∀ p ∈ S, p.Prime)
    {d : ℕ} (hd : 0 < d) (hc : ∀ p ∈ S, p.Coprime d) :
    Tendsto (mean (free d S)) atTop (𝓝 (V S / (d:ℝ))) := by
  induction S using Finset.induction_on generalizing d with
  | empty => simpa [V] using free_zero hd
  | @insert p S hp ih =>
    have pr := hs _ (mem_insert_self p S)
    have cp := hc _ (mem_insert_self p S)
    have h' (q) (hq : q ∈ S) := hs q (mem_insert_of_mem hq)
    have c' (q) (hq : q ∈ S) := hc q (mem_insert_of_mem hq)
    have c'' (q) (hq : q ∈ S) : q.Coprime (p*d) := by
      apply Nat.Coprime.mul_right _ (c' q hq)
      exact (Nat.coprime_primes (h' _ hq) pr).mpr (by rintro rfl;contradiction)
    have step (n) : free d (insert p S) n = free d S n - free (p*d) S n := by
      have he : p*d ∣ n ↔ p ∣ n ∧ d ∣ n :=
        ⟨fun e => ⟨(dvd_mul_right ..).trans e,(dvd_mul_left ..).trans e⟩,
          fun e => cp.mul_dvd_of_dvd_of_dvd e.1 e.2⟩
      simp only [free,forall_mem_insert,he]
      split_ifs <;> first | norm_num1;done | tauto
    have ht := (ih h' hd c').sub (ih h' (Nat.mul_pos pr.pos hd) c'')
    have ve : V (insert p S)/(d:ℝ) = V S/d - V S/↑(p*d:ℕ) := by
      rw [V,prod_insert hp,Nat.cast_mul]
      unfold V
      ring
    rw [ve]
    change Tendsto (fun X => mean (free d (insert p S)) X) _ _
    simpa only [mean,step,sum_sub_distrib,sub_div] using ht

theorem density_cost (i : ℕ) : V (primes i) ≤ Real.exp (-1) := by
  calc
    _ ≤ ∏ p ∈ primes i, Real.exp (-(1/(p:ℝ))) := by
      apply prod_le_prod₀
      · intro p hp
        have : (1:ℝ) ≤ p := by exact_mod_cast (member hp).2.2.one_le
        exact sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num) this |>.trans (by norm_num))
      intro p _
      linarith [Real.add_one_le_exp (-(1/(p:ℝ)))]
    _ ≤ _ := by rw [← Real.exp_sum,sum_neg_distrib,Real.exp_le_exp];linarith [mass i]

end Example

end PrimeWords
