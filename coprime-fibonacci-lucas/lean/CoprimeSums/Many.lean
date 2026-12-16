module

public import CoprimeSums.Injection

@[expose] public section
noncomputable section
namespace CoprimeSums
open Finset

namespace World

theorem square_le (w : World) : w.D^2 ≤ w.H := by
  rw [w.Dm,w.Hm,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem low_cost {H d : ℕ} (hd : 0 < d) (hle : d ≤ H) : H ≤ 2*d*(H/d) := by
  have h1 : 1 ≤ H/d := (Nat.le_div_iff_mul_le hd).mpr (by simpa)
  have h2 := Nat.mul_le_mul_left d (show H/d+1 ≤ 2*(H/d) by omega)
  exact (Nat.lt_mul_div_succ H hd).le.trans (h2.trans (by ring_nf; exact le_rfl))

theorem harmonics (H A L n : ℕ) (ha : 0 < A)
    (h : ∀ j < 2^n, A*(1+j*L) ≤ H) :
    H*n ≤ 4*A*(L+1)*(∑ j ∈ Ico 1 (2^n), H/(A*(1+j*L))) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hk := Nat.two_pow_pos k
    have hle : 2^k ≤ 2^(k+1) := by rw [pow_succ]; omega
    specialize ih fun j hj => h j (hj.trans_le hle)
    rw [← sum_Ico_consecutive _ hk hle,Nat.mul_succ H k,mul_add (4*A*(L+1))]
    refine Nat.add_le_add ih (Nat.le_of_mul_le_mul_left ?_ hk)
    rw [← mul_assoc,mul_sum]
    calc
      _ = ∑ _j ∈ Ico (2^k) (2^(k+1)), H := by
        rw [sum_const,smul_eq_mul,Nat.card_Ico,pow_succ,show 2^k*2-2^k = 2^k by omega]
      _ ≤ _ := by
        refine sum_le_sum fun j hj => ?_
        have h' := (mem_Ico.mp hj).2
        refine (low_cost (by positivity) (h j h')).trans (Nat.mul_le_mul_right _ ?_)
        have hd : 1+j*L ≤ 2^(k+1)*(L+1) := by
          rw [mul_add,mul_one,add_comm (_*L)]; exact Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ h'.le)
        have hh := Nat.mul_le_mul_left (2*A) hd
        rw [pow_succ] at hh
        linarith only [hh]

def expense (q R : ℕ) := 4*(margin q * R)*(avoidFactor q+1)

theorem lower (w : World) {q R n : ℕ} (hr : 0 < R)
    (hm : w.m = 2*n) (hn : avoidFactor q+1 ≤ 2^n) (ha : margin q*R ≤ w.D) :
    w.H*n ≤ expense q R * w.bits q R := by
  let L := avoidFactor q
  have hl : 0 < L := Nat.mul_pos (Nat.factorial_pos _) (by omega)
  have hu (j : ℕ) (hj : j < 2^n) : 1+j*L ≤ w.D := by
    rw [w.Dm,hm,two_mul,pow_add]
    exact (show 1+j*L ≤ 2^n*(L+1) by
      rw [mul_add,mul_one,add_comm (_*L)]; exact Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ hj.le)).trans
      (Nat.mul_le_mul_left _ hn)
  have hsub : (Ico 1 (2^n)).image (fun j => 1+j*L) ⊆ w.rows q := by
    intro d hd
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hd
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hu j (mem_Ico.mp hj).2⟩,
      (Nat.coprime_add_mul_right_left _ _ _).mpr (Nat.coprime_one_left L)⟩
  have ht := harmonics w.H (margin q*R) L n (by unfold margin; positivity) (by
    intro j hj
    exact (Nat.mul_le_mul ha (hu j hj)).trans (by rw [←sq]; exact w.square_le))
  refine ht.trans (Nat.mul_le_mul_left _ ?_)
  unfold bits
  have hi : Function.Injective (fun j : ℕ => 1+j*L) :=
    fun _ _ he => Nat.mul_right_cancel hl (Nat.add_left_cancel he)
  rw [← sum_image (f := fun d => w.H/(margin q*R*d)) hi.injOn]
  exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)

end World
end CoprimeSums
