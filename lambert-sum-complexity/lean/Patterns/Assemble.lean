module
public import Patterns.World

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

namespace Layer
open E257 Real Finish
variable {P : Scale} {K H R a W t r b C Q : ℕ} {β E y : ℝ}
variable {f u : ℕ → ℤ}

theorem Balanced.read (g : Balanced f a t r W P.banned P.Z y)
    (hl : Limit f R P.Z P.banned (3*P.X) r) (ha : a ∈ Icc 1 R) (haz : (a:ℝ) ≤ P.Z)
    (q : ℕ) (hq : freePart P q) (hc : Sieve.clean (P.banned ∪ g.P) q)
    (hy : ∀ x, (↑(a*(∏ p ∈ row g.T x,p)*q) : ℝ) ≤ 3*P.X) :
    √(t:ℝ) ≤ |(↑(∑ x, orientation x * contribution f (a*(∏ p ∈ row g.T x,p)*q) : ℤ):ℝ)| := by
  have hp : avail P.Z P.banned q.primeFactors := by
    intro p h
    obtain ⟨h,hd,_⟩ := Nat.mem_primeFactors.mp h
    exact ⟨h,hq.2 p h hd⟩
  have hd : Disjoint g.P q.primeFactors := by
    apply disjoint_left.mpr
    intro p h h'
    obtain ⟨h',hd',_⟩ := Nat.mem_primeFactors.mp h'
    exact hc.2 p h' hd' (mem_union_right _ h)
  have hm := hl.mix g.sorted g.clean hp hd ha haz
  rw [Nat.prod_primeFactors_of_squarefree hq.1] at hm
  rw [hm hy]
  apply sqrt_le_iff.mpr
  rw [sq_abs]
  exact ⟨abs_nonneg _,by exact_mod_cast g.signal⟩

theorem Balanced.seed (g : Balanced f a t r W P.banned P.Z y)
    (ha : a ∈ Icc 1 R) (hnum : t*r+r*(2*cost) ≤ t*t)
    (hsize : t*log y + r*(2*cost*log P.Z) ≤ log P.X/300) (x : Corner r) :
    Pool.Seed (Function.support f) P R t t a (∏ p ∈ row g.T x,p) := by
  have h := g.clean.sub (g.sorted.sub x)
  refine ⟨(mem_Icc.mp ha).1,(mem_Icc.mp ha).2,h.prod_pos,⟨h.sqfree,h.free⟩,?_,?_⟩
  · have he : (∏ p ∈ row g.T x,p).primeFactors.card = Ω (∏ p ∈ row g.T x,p) :=
      List.toFinset_card_of_nodup ((Nat.squarefree_iff_nodup_primeFactorsList h.prod_pos.ne').mp h.sqfree)
    rw [h.factors] at he
    rw [← he]
    exact (card_le_card (g.sorted.sub x)).trans (g.count.trans hnum)
  · rw [← log_le_iff_le_exp (by exact_mod_cast h.prod_pos),← h.mass]
    exact (mass_mono (g.sorted.sub x)).trans (g.weight.trans hsize)

theorem corner_count (tab : Box.Tables K H P.s R a β) (hr : r ≤ P.s) :
    (Fintype.card (Corner r):ℝ) ≤ K := by
  have h : (0:ℝ) < K := by exact_mod_cast (by have := tab.big; omega : 0 < K)
  simp only [Corner,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  rw [← Real.log_le_log_iff (by positivity) h,Real.log_pow]
  have hl : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  linarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg r), tab.length, Nat.cast_le (α:=ℝ) |>.mpr hr]

theorem fit {U : ℝ} (hu : 1 ≤ U) (hc : (C:ℝ) ≤ U) (hQ : (Q:ℝ) ≤ U)
    (hR : (R:ℝ) ≤ U) (ht : (t:ℝ) ≤ U) {d : ℝ} (hd : 0 ≤ d) (hd' : d ≤ U) (s : ℕ) :
    (Q:ℝ)*(C*d*(R*(U+1)^s) + √(t:ℝ)) ≤ (U+1)^(s+5) := by
  have hsq : √(t:ℝ) ≤ U := sqrt_le_iff.mpr ⟨by linarith,ht.trans (by nlinarith)⟩
  have h1 : 0 < U := by linarith
  have h2 : 1 ≤ (U+1)^s := one_le_pow₀ (by linarith)
  calc
    _ ≤ (U+1)*((U+1)*(U+1)*((U+1)*(U+1)^s) + (U+1)) := by gcongr <;> linarith
    _ ≤ (U+1)*((U+1)*(U+1)*((U+1)*(U+1)^s) + (U+1)*(U+1)*((U+1)*(U+1)^s)) := by
      gcongr
      exact le_trans (le_mul_of_one_le_right (by positivity) (by linarith))
        (le_mul_of_one_le_right (by positivity) (one_le_mul_of_one_le_of_one_le (by linarith) h2))
    _ = 2*(U+1)^(s+4) := by rw [pow_add]; ring
    _ ≤ _ := by rw [pow_succ' _ (s+4)]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end Layer

end Patterns
