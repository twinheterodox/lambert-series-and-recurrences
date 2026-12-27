module
public import Patterns.PrimeStage

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

namespace Prism
open E257 Box CRT
open scoped Classical
variable {S : Finset ℕ} {K H B m R A Λ W α Δ Z s k c L M r r' y j : ℕ} {u : ℝ}
variable {T : Finset (StringAt ↥S K)}

def label (T : Finset (StringAt ↥S K)) (m B α Δ : ℕ) (w : ↥T) :=
  prime (S:=S) m B α Δ w.val

def add (T : Finset (StringAt ↥S K)) (m B α Δ : ℕ) :=
  ∏ w : ↥T, label T m B α Δ w ^ 2

structure Joined (T : Finset (StringAt ↥S K)) (m B α Δ W r r' : ℕ) : Prop where
  inside : T ⊆ strings ↥S K m
  old : r' ≡ α*r [MOD W]
  fresh : ∀ w : ↥T, (r':ℤ) ≡ (Δ:ℤ)*V K m B (gen S) w.val [ZMOD (label T m B α Δ w:ℤ)^2]

namespace Chosen
variable (d : Chosen S K H m R A B Λ W Z s α Δ)
include d

lemma pair (ht : T ⊆ strings ↥S K m) : Pair (label T m B α Δ) := by
  intro v w hn
  exact (Nat.coprime_primes (d.labels _ (ht v.property)) (d.labels _ (ht w.property))).mpr
    (fun h => hn (Subtype.ext (d.inj (ht v.property) (ht w.property) h)))

lemma old_cop (ht : T ⊆ strings ↥S K m) (w : ↥T) :
    W.Coprime (label T m B α Δ w ^ 2) :=
  ((d.cop (ht w.property)).symm.of_dvd_left d.dvd).pow_right _

lemma join (ht : T ⊆ strings ↥S K m) (r : ℕ) : ∃ r', Joined T m B α Δ W r r' := by
  obtain ⟨r',ho,hn⟩ := many_classes
    (fun w => pow_pos (d.labels _ (ht w.property)).pos 2)
    ((d.pair ht).pow 2) (d.old_cop ht) (α*r)
    (fun w => (Δ:ℤ)*V K m B (gen S) w.val)
  exact ⟨r',ht,ho,fun w => by simpa only [Nat.cast_pow,label] using hn w⟩

lemma old {x : ℤ} {y₀ : ℕ} (g : Joined T m B α Δ W r r')
    (w : ↥T) (hy : At r' (W * add T m B α Δ) y (output S K m B α Δ x w.val))
    (h₀ : At r W y₀ x) : Nat.gcd y W = Nat.gcd y₀ W := by
  have h := hy.of_dvd (dvd_mul_right W _)
  have hc : α.Coprime W := d.base.coprime_iff_not_dvd.mpr fun he =>
    (d.size'.2.1.trans_lt d.size'.2.2.1).not_ge (Nat.le_of_dvd d.hw he)
  have hz : (Δ:ℤ) ≡ 0 [ZMOD (W:ℤ)] := by
    rw [Int.modEq_zero_iff_dvd]; exact_mod_cast d.dvd
  have hx : output S K m B α Δ x w.val ≡ (α:ℤ)*x [ZMOD (W:ℤ)] := by
    simpa only [output,zero_mul,add_zero] using
      (hz.mul_right (proj K m B x (gen S) w.val)).add_left ((α:ℤ)*x)
  have hy' : At (α*r) W (α*y₀) (α*x) := by
    unfold At at *
    rw [Nat.cast_mul,Nat.cast_mul,← mul_add]
    exact h₀.mul_left _
  exact ((h.change g.old hx).same hy').trans (hc.gcd_mul_left_cancel _)

end Chosen
end Prism

end Patterns
