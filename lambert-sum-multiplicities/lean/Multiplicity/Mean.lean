module
public import Multiplicity.Short

@[expose] public section
namespace Multiplicity.Primes
open Finset E257.Sieve Real
noncomputable section

variable {S : Finset ℕ} {i : Row} {W X J e r h j k x : ℕ} {T u : ℝ}

theorem sum_short {y : ℕ → ℕ} (hu : 1 ≤ u)
    (h : ∀ x ∈ S, 0 < y x ∧ (y x:ℝ) ≤ u^k) :
    ∑ x ∈ S, tau (y x) ≤ ∑ d ∈ possible S y (u^2),
      (2*tau d)^k * ((S.filter fun x => d ∣ y x).card:ℝ) := by
  simp_rw [← sum_boole,mul_sum]
  rw [sum_comm (s:=possible S y _)]
  refine sum_le_sum fun x hx => ?_
  obtain ⟨d,hd,hd',hτ⟩ := short_divisor (h x hx).1 hu (h x hx).2
  have hm : d ∈ possible S y (u^2) := (in_possible _).mpr
    ⟨⟨Nat.pos_of_dvd_of_pos hd (h x hx).1,Nat.le_floor hd'⟩,x,hx,hd⟩
  refine le_trans ?_ (single_le_sum (f:=fun d => (2*tau d)^k * (if d ∣ y x then (1:ℝ) else 0))
    (fun d _ => by have := tau_nn d; split <;> positivity) hm)
  simpa [hd] using hτ

theorem Sample.mean (s : Sample X W r h J e T S) (hj : 0 < j)
    (hu : 1 ≤ u) (hl : u^2 = level T)
    (hy : ∀ x ∈ S, 0 < remPart W i j x ∧ (remPart W i j x:ℝ) ≤ u^k) :
    ∑ x ∈ S, tau (remPart W i j x) ≤
      2^k * 60000000*j * moment (possible S (remPart W i j) (level T)) (k+2) * S.card := by
  have hb := sum_short hu hy
  rw [hl] at hb
  refine hb.trans ?_
  rw [moment,mul_sum,sum_mul]
  refine sum_le_sum fun d hd => ?_
  obtain ⟨⟨hd₀,hd₁⟩,_⟩ := (in_possible _).mp hd
  have hc := s.frequency i hj hd₀ ((Nat.cast_le.mpr hd₁).trans (Nat.floor_le (by unfold level; positivity)))
  have hp : 0 < (d:ℝ) := Nat.cast_pos.mpr hd₀
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [mul_assoc]
  refine le_trans (mul_le_mul_of_nonneg_left hc (by have := tau_nn d; positivity)) ?_
  exact le_of_eq (by field_simp; ring)

theorem Sample.size (s : Sample X W r h J e T S) (hi : i ∈ rows h) (hh : 0 < h)
    (hx : x ∈ S) {n : ℕ} (hn : 4*h+1 ≤ n) (hnx : X ≤ n) (hnj : j ≤ n) :
    poly i x+j ≤ n^3 := by
  have hx' := (s.primes x hx).2.2.1
  have hb : (if i.2 then x^2 else x) ≤ (2*n)^2 := by
    split
    · exact Nat.pow_le_pow_left (by omega) _
    · nlinarith
  calc
    _ ≤ h*(2*n)^2+n := Nat.add_le_add (Nat.mul_le_mul (Nat.le_of_dvd hh (row_dvd hi)) hb) hnj
    _ ≤ (4*h+1)*n^2 := by nlinarith
    _ ≤ n^3 := by rw [show n^3=n*n^2 by ring]; exact Nat.mul_le_mul_right _ hn

theorem Sample.short (s : Sample X W r h J e T S) (hi : i ∈ rows h) (hh : 0 < h)
    (hx : 4*h+1 ≤ X) (hj : 0 < j) (hj' : j ≤ X) :
    ∑ x ∈ S, tau (remPart W i j x) ≤
      2^60 * 60000000*j * moment (possible S (remPart W i j) (level T)) 62 * S.card := by
  have ht := s.big
  refine s.mean hj (u:=exp (T/20)) (by rw [one_le_exp_iff]; linarith)
    (by rw [← exp_nat_mul,level]; norm_num; ring_nf) ?_
  intro x hx'
  have hn : 0 < poly i x+j := by omega
  have hm := (Nat.le_of_dvd hn (rem_dvd W i j x)).trans (s.size hi hh hx' hx le_rfl hj')
  refine ⟨Nat.pos_of_dvd_of_pos (rem_dvd _ _ _ _) hn,le_trans (Nat.cast_le.mpr hm) ?_⟩
  rw [Nat.cast_pow,← s.log,← exp_nat_mul,← exp_nat_mul]
  norm_num
  ring_nf
  exact le_rfl

end
end Multiplicity.Primes
