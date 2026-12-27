module
public import Patterns.Marker

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

namespace Signal
open E257 Sieve Real
open scoped Classical
variable {A : Set ℕ} {a b n t D Z k P H L K : ℕ}
open CRT Prism
variable {s l M W₀ r₀ X j y Q r : ℕ}
variable {B : Bundle K H s l M Z W₀ r₀ (s/2)} {σ : B.Idx → Bool}
variable {g : Game A a t L X B σ} {z : ℕ} {T : ℝ}

structure Calibration (A : Set ℕ) (a b K t P r L X : ℕ) : Prop where
  a_pos : 0 < a
  stage : Depth b K P r L (height A a t)
  cap : height A a (t+P) ≤ 2^(P+1)*height A a t
  stable : ∀ D, Legal X (t+P) D → count A (a*D) ≤ height A a (t+P)

namespace Trial.Choice
variable {d : Trial g T} (c : Choice d b P z)
include c

theorem peak (h : Calibration A a b K t P r L X) (i : B.Idx) (hi : σ i = true) :
    height A a t ≤ count A (d.m i z+L) ∧
      count A (d.m i z+L) ≤ 2^(P+1)*height A a t := by
  have hq := (c.legal i L (by have := g.low; omega) (Or.inr rfl)).2
  have hd := (g.marks.legal i).reduce g.high'
  have he : d.m i z+L = a * g.d i * d.q i L z := by
    rw [d.signal g.low g.high,ite_eq_left rfl,Signal.small,g.origin.exact]
  rw [he]
  constructor
  · exact (g.marks.on i hi).trans (count_mono (dvd_mul_right _ _)
      (Nat.mul_pos (Nat.mul_pos h.a_pos hd.1) hq.1))
  · rw [mul_assoc]
    apply le_trans _ h.cap
    apply h.stable
    refine ⟨Nat.mul_pos hd.1 hq.1,?_,?_⟩
    · rw [Ω_mul hd.1 hq.1]; exact Nat.add_le_add hd.2.1 hq.2.1
    · intro p hp he
      exact (hp.dvd_mul.mp he).elim (hd.2.2 _ hp) (hq.2.2 _ hp)

theorem interval (h : Calibration A a b K t P r L X) {q : ℝ}
    (hq : 0 < q) (hq' : q ≤ (b:ℝ)^r) (i : B.Idx) :
    q*E257.T A b (d.m i z+K) < (b:ℝ)^K ∧
      (σ i = true ↔ 2^P < E257.T A b (d.m i z+K)) := by
  let e := h.stage
  have hr := c.rem i
  have hn := d.nonneg e.base i z
  unfold rest at hr hn
  refine ⟨e.below hq hq' ?_,?_⟩
  · have ht : d.term b i z ≤ (b:ℝ)^(K-3*r) := by
      unfold term; split
      next hi =>
        obtain ⟨h1,h2⟩ := c.peak h i hi
        rw [← count_cast,Int.cast_natCast]
        exact (e.size h1 h2).2
      · positivity
    linarith only [hr,ht]
  · constructor
    · intro hi
      obtain ⟨h1,h2⟩ := c.peak h i hi
      refine e.above.trans_le ((e.size h1 h2).1.trans ?_)
      unfold term at hn
      rw [ite_eq_left hi,← count_cast,Int.cast_natCast] at hn
      exact sub_nonneg.mp hn
    · intro ht
      by_contra h'
      rw [term,ite_eq_right h',sub_zero] at hr
      exact ht.not_ge hr

end Trial.Choice

structure Decoder (A : Set ℕ) (b r : ℕ) where
  Q : ℤ
  u : ℕ → ℤ
  pos : 0 < Q
  le : (Q:ℝ) ≤ (b:ℝ)^r
  value : ∀ m, (u m:ℝ) = Q * E257.T A b m
  step : ∀ m, u (m+1) = b * u m - Q * F A (m+1)

theorem Decoder.equal (e : Decoder A b r) (hb : 2 ≤ b)
    (hn : (e.Q:ℝ)*E257.T A b (n+K) < (b:ℝ)^K)
    (hy : (e.Q:ℝ)*E257.T A b (y+K) < (b:ℝ)^K)
    (he : ∀ j, 1 ≤ j → j ≤ K → count A (n+j) = count A (y+j)) :
    E257.T A b (n+K) = E257.T A b (y+K) := by
  have hq : (0:ℝ) < e.Q := by exact_mod_cast e.pos
  have hu (x : ℕ) : 0 ≤ e.u (x+K) := by
    apply (Int.cast_nonneg_iff (R:=ℝ)).mp
    rw [e.value]; exact mul_nonneg hq.le (T_pos A hb _)
  rw [← e.value] at hn hy
  have hn' : e.u (n+K) < (b:ℤ)^K := by exact_mod_cast hn
  have hy' : e.u (y+K) < (b:ℤ)^K := by exact_mod_cast hy
  have h : (b:ℤ)^K ∣ e.u (n+K) - e.u (y+K) := by
    rw [E257.backward A e.step,E257.backward A e.step]
    have heq : ∀ j ∈ range K, F A (n+j+1) = F A (y+j+1) := by
      intro j hj
      rw [add_assoc,add_assoc,← count_cast,← count_cast,he (j+1) (by omega) (mem_range.mp hj)]

    rw [show (∑ j ∈ range K, (b:ℤ)^(K-1-j) * F A (n+j+1)) = ∑ j ∈ range K, (b:ℤ)^(K-1-j) * F A (y+j+1)
      from sum_congr rfl (fun j hj => by rw [heq _ hj]),sub_sub_sub_cancel_right,← mul_sub]
    exact dvd_mul_right _ _
  have h0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs h (by have := hu n; have := hu y; omega)
  apply mul_left_cancel₀ hq.ne'
  rw [← e.value,← e.value,sub_eq_zero.mp h0]

end Signal

end Patterns
