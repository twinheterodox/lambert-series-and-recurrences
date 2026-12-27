module
public import Patterns.Clusters
public import Patterns.Tables

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

/-- Finite existence in Green and Tao, Ann. of Math. 167 (2008), Theorem 1.1. -/
def PrimeProgressions : Prop :=
  ∀ n : ℕ, ∃ a d : ℕ, 0 < d ∧ ∀ i < n, Nat.Prime (a + d*i)

namespace Prism
open E257 Box CRT
open scoped Classical
variable {S : Finset ℕ} {K H B m R A Λ W α Δ Z s k c L M r r' y j : ℕ} {u : ℝ}
variable {T : Finset (StringAt ↥S K)}

lemma progression (gt : PrimeProgressions) (hw : 0 < W) (N D : ℕ) :
    ∃ α Δ : ℕ, 0 < Δ ∧ W ∣ Δ ∧ Δ*D < α ∧
      ∀ i ≤ N, Nat.Prime (α + Δ*i) := by
  obtain ⟨a,d,hd,h⟩ := gt (W*D+1+W*N+1)
  refine ⟨a + d*(W*D+1),d*W,by positivity,dvd_mul_left _ _,by nlinarith,?_⟩
  intro i hi
  rw [add_assoc,mul_assoc d W i,← mul_add]
  exact h _ (by have := Nat.mul_le_mul_left W hi; omega)

def prime {S : Finset ℕ} {K : ℕ} (m B α Δ : ℕ) (w : StringAt ↥S K) :=
  α + Δ*(U K m B (gen S) w).toNat

structure Chosen (S : Finset ℕ) (K H m R A B Λ W Z s α Δ : ℕ) : Prop where
  sz : Sized S K H m R A B Λ
  hk : 2 ≤ K
  hw : 0 < W
  hd : 0 < Δ
  dvd : W ∣ Δ
  size : Δ*(A^11 + Λ*A^(2^(s+1)) + Z + 1) < α
  base : Nat.Prime α
  labels : ∀ w ∈ strings ↥S K m, Nat.Prime (prime m B α Δ (S:=S) w)

theorem choose (gt : PrimeProgressions) (sz : Sized S K H m R A B Λ)
    (hk : 2 ≤ K) (hw : 0 < W) (Z s : ℕ) :
    ∃ α Δ, Chosen S K H m R A B Λ W Z s α Δ := by
  obtain ⟨α,Δ,hd,hw',ha,h⟩ := progression gt hw (A^6) (A^11 + Λ*A^(2^(s+1)) + Z + 1)
  refine ⟨α,Δ,sz,hk,hw,hd,hw',ha,by simpa using h 0 (Nat.zero_le _),?_⟩
  intro w hw
  apply h
  have := (sz.U_bound hw).2.abs
  omega

namespace Chosen
variable (d : Chosen S K H m R A B Λ W Z s α Δ)
include d

theorem size' : Δ*A^11 < α ∧ W ≤ Δ ∧ Δ < α ∧ Z < α ∧ A^11 < α ∧
    Δ*(Λ*A^(2^(s+1))) ≤ α := by
  have h := d.size
  have hd := d.hd
  have hv := Nat.le_of_dvd hd d.dvd
  have hp := (Nat.le_mul_of_pos_left _ hd).trans_lt h
  simp only [mul_add,mul_one] at h
  omega

theorem formula {w} (hw : w ∈ strings ↥S K m) :
    (prime m B α Δ (S:=S) w:ℤ) = (α:ℤ) + Δ*U K m B (gen S) w := by
  unfold prime
  simp only [Nat.cast_add,Nat.cast_mul,Int.toNat_of_nonneg (d.sz.U_bound hw).1]

theorem out {w} (hw : w ∈ strings ↥S K m) (x : ℤ) :
    output S K m B α Δ x w = (prime m B α Δ (S:=S) w:ℤ)*x - Δ*V K m B (gen S) w := by
  rw [d.formula hw,output,proj]
  ring

theorem inj : Set.InjOn (prime (S:=S) (K:=K) m B α Δ) (strings ↥S K m) := by
  intro v hv w hw he
  have h := congrArg (Nat.cast : ℕ → ℤ) he
  rw [d.formula hv,d.formula hw] at h
  exact distinct_U d.sz.basis d.sz.room.gap hv hw
    (mul_left_cancel₀ (by exact_mod_cast d.hd.ne' : (Δ:ℤ) ≠ 0) (add_left_cancel h))

theorem cop {w} (hw : w ∈ strings ↥S K m) :
    (prime m B α Δ (S:=S) w).Coprime Δ :=
  (d.labels _ hw).coprime_iff_not_dvd.mpr
    (fun h => (d.size'.2.2.1.trans_le (Nat.le_add_right _ _)).not_ge (Nat.le_of_dvd d.hd h))

theorem rough {w} (hw : w ∈ strings ↥S K m) :
    Stage.Rough (A^11) (prime m B α Δ (S:=S) w) := by
  intro p hp h
  rw [(Nat.prime_dvd_prime_iff_eq hp (d.labels _ hw)).mp h]
  exact d.size'.2.2.2.2.1.trans_le (Nat.le_add_right _ _)

end Chosen
end Prism

end Patterns
