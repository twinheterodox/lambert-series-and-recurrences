module

public import CoprimeSums.Rows

@[expose] public section
noncomputable section
namespace CoprimeSums
open Finset

open scoped Classical

namespace Table

def decode (q a r : ℕ) :=
  (Classical.epsilon fun i => a*i ≡ r [MOD q]) % q

theorem decode_ok {n q k i : ℕ} (hc : n.Coprime q) (h : n*i ≡ k [MOD q]) :
    decode q (n%q) k = i%q := by
  have hd : ∃ x, (n%q)*x ≡ k [MOD q] :=
    ⟨i, ((Nat.mod_modEq n q).mul_right i).trans h⟩
  let t := Classical.epsilon fun x => (n%q)*x ≡ k [MOD q]
  have ht : (n%q)*t ≡ k [MOD q] := Classical.epsilon_spec hd
  exact Nat.ModEq.cancel_left_of_coprime hc.symm.gcd_eq_one
    (((Nat.mod_modEq n q).symm.mul_right t).trans (ht.trans h.symm))

theorem representative {q : ℕ} (hq : 0 < q) (k : ℕ) : ∃ r ∈ Icc 1 q, k ≡ r%q [MOD q] := by
  by_cases he : k%q = 0
  · exact ⟨q,mem_Icc.mpr ⟨hq,le_rfl⟩,by simp [Nat.ModEq,he]⟩
  · exact ⟨k%q,mem_Icc.mpr ⟨Nat.pos_of_ne_zero he,(Nat.mod_lt k hq).le⟩,by simp [Nat.ModEq]⟩

theorem infinite {F : Type} [Field F] [NumberField F] {σ : F →+* ℂ} {α : F} (h : Base σ α)
    {S : Set ℕ} {q : ℕ} {c : ℕ → ℕ → F} (hq : 0 < q) (hc : (Set.range c).Finite)
    (hi : S.Infinite) (hp : ∀ n ∈ S, 1 < n) (hs : S.Pairwise Nat.Coprime)
    (hcop : ∀ n ∈ S, n.Coprime q) (ha : ∀ n ∈ S, ∃ i < q, c n i ≠ 0) :
    (∑' n, lambert σ α S q c n) ∉ Set.range σ := by
  let := hc.fintype
  let ι := ↥(Set.range c) × Fin q
  let color (n : ℕ) : ι := (⟨c n,n,rfl⟩,⟨n%q,Nat.mod_lt n hq⟩)
  let f (a : ι) (k : ℕ) := a.1.val (decode q a.2 k)
  have hu (n : ℕ) (hn : n ∈ S) : ∃ r ∈ Icc 1 q, f (color n) (r%q) ≠ 0 := by
    obtain ⟨i,hi',hz⟩ := ha n hn
    obtain ⟨r,hr,he⟩ := representative hq (n*i)
    refine ⟨r,hr,?_⟩
    change c n (decode q (n%q) (r%q)) ≠ 0
    rwa [decode_ok (hcop n hn) he,Nat.mod_eq_of_lt hi']
  rintro ⟨y,hy⟩
  apply h.exclude hi hp hs hq hu (y := y)
  unfold Tail.Series
  rw [hy]
  refine (change_order h hq hc (fun n hn => Nat.zero_lt_of_lt (hp n hn))).2.congr_fun ?_
  intro k
  congr 2
  unfold digit
  refine sum_congr rfl fun n hn => ?_
  obtain ⟨_,hm,hd⟩ := mem_filter.mp hn
  have he : n*(k/n) ≡ k%q [MOD q] := by rw [Nat.mul_div_cancel' hd]; exact (Nat.mod_modEq k q).symm
  exact congrArg (c n) (decode_ok (hcop n hm) he)

end Table
end CoprimeSums
