module

public import RareRepeats.LambertVariation.Multiples

@[expose] public section
noncomputable section
namespace LambertVariation.Cube
open Finset Real Filter
open scoped Classical

open Sieve

variable {j : ℕ} {E : Finset ℕ} {f : ℕ → ℤ} {u : ℕ → ℕ} {c : ℝ}

def affected (f : ℕ → ℤ) (E : Finset ℕ) (u : ℕ → ℕ) (j : ℕ) (c t : ℝ) (n : ℕ) :=
  ∃ v : ℕ, exp (c*t) ≤ v ∧ v ∣ n+j ∧ ¬(2:ℤ) ∣ corners f E u v

theorem Rare.scarce (hr : Rare f E u) (hc : 0 < c) (hj : 0 < j) :
    Thin (affected f E u j c) := by
  obtain ⟨δ,hd,h⟩ := hr
  let w := δ*c/4
  have hw : 0 < w := by unfold w; positivity
  let L (i : ℕ) := c+i*w
  have hl (i : ℕ) : c ≤ L i := le_add_of_nonneg_right (by positivity)
  have step (i : ℕ) : L (i+1) = L i + w := by unfold L;push_cast;ring
  let B (i : ℕ) (t : ℝ) := wins f E u ((L i+2*w)*t)
  have single (i : ℕ) :
      Thin (fun t n => ∃ v : ℕ, v ∈ B i t ∧ exp (L i*t) ≤ v ∧ v ∣ n+j) := by
    have hp := hc.trans_le (hl i)
    refine band (b:=(1-δ)*(L i+2*w)) ?_ ?_ hj
    · nlinarith [mul_le_mul_of_nonneg_left (hl i) hd.le,show 4*w=δ*c by unfold w;ring]
    obtain ⟨b,hb⟩ := eventually_atTop.1 h
    filter_upwards [eventually_ge_atTop (b/(L i+2*w))] with t ht
    rw [mul_assoc]
    exact hb _ ((div_le_iff₀ (by positivity)).mp ht |>.trans_eq (mul_comm _ _))
  obtain ⟨k,hk⟩ := exists_nat_gt (100000/w)
  have hx : 100000 ≤ L k := by
    unfold L
    linarith [(div_lt_iff₀ hw).mp hk]
  have parts (m : ℕ) (t x : ℝ) (h1 : exp (c*t) ≤ x)
      (h2 : x ≤ exp (L (m+1)*t)) :
      ∃ i ∈ range (m+1), exp (L i*t) ≤ x ∧ x ≤ exp (L (i+1)*t) := by
    induction m with
    | zero => exact ⟨0,by simp,by simpa [L] using h1,h2⟩
    | succ m ih =>
      rcases le_total x (exp (L (m+1)*t)) with h'|h'
      · obtain ⟨i,hi,h3⟩ := ih h'
        exact ⟨i,mem_range.mpr (by have := mem_range.mp hi;omega),h3⟩
      exact ⟨m+1,mem_range.mpr (by omega),h',h2⟩
  refine (Thin.any (T:=range (k+1)) (fun i _ => single i)).mono ?_
  filter_upwards [shrink hw (side E u),shrink (by norm_num : (0:ℝ)<65536) j,
    eventually_ge_atTop 1] with t hs he ht n hn h'
  obtain ⟨v,hv,hdiv,hg⟩ := h'
  have hp : 0 < v := by exact_mod_cast (exp_pos _).trans_le hv
  have hy : j ≤ Sieve.length t := by exact_mod_cast he.trans (length_lb t)
  have h2 : (v:ℝ) ≤ exp (L (k+1)*t) := by
    refine le_trans ?_ ((length_ub ht).trans ?_)
    · have := Nat.le_of_dvd (by omega : 0 < n+j) hdiv
      exact_mod_cast (show v ≤ 4*Sieve.length t by omega)
    · rw [step]
      gcongr
      linarith
  obtain ⟨i,hi,hl',hu⟩ := parts k t v hv h2
  refine ⟨i,hi,v,mem_filter.mpr ⟨mem_Icc.mpr ⟨hp,Nat.le_floor ?_⟩,Nat.le_floor ?_,hg⟩,hl',hdiv⟩
  · refine hu.trans ?_
    rw [step]
    gcongr
    linarith
  · rw [Nat.cast_mul]
    refine (mul_le_mul hu hs (by positivity) (by positivity)).trans ?_
    rw [step,← exp_add,show (L i+w)*t+w*t=(L i+2*w)*t by ring]

end LambertVariation.Cube
