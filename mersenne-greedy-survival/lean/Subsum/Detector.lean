module
public import Subsum.Truncate

@[expose] public section

noncomputable section
namespace Subsum
open Finset

open scoped Classical

def agrees (L i : ℕ) (x : ℝ) (A : Finset ℕ) : Prop :=
  ∃ z : ℤ, |x - z - 2^(i-1)*amount A| ≤ 2 * u L

structure Lower (m X L v s : ℕ) (f : ℕ → ℝ) (A : Finset ℕ) : Prop where
  high : ∀ d ∈ A, m < d
  size : #A ≤ X
  below : ∀ i < v, Reach m v s i → agrees L i (f i) A

structure Fit (m X L v s : ℕ) (f : ℕ → ℝ) (A : Finset ℕ) : Prop extends
    Lower m X L v s f A where
  top : agrees L v (f v) A

def Bad (m X L v s : ℕ) (f : ℕ → ℝ) : Prop :=
  (∃ A, Fit m X L v s f A ∧ ∀ d ∈ A, d < v) ∨
  (∃ A B, Fit m X L v s f A ∧ Fit m X L v s f B ∧ v ∉ A ∧ v ∈ B)

variable {m X L v s i j n : ℕ} {A B : Finset ℕ} {f g : ℕ → ℝ}

theorem Lower.down (h : Lower m X L v s f A) (hj : j ≤ s) (hi : i ∈ kids m v j) :
    Fit m X L i (s-j) f A := by
  have he := (child hi).2.1
  exact ⟨⟨h.high,h.size,fun d hd hr => h.below d (hd.trans he) (.via hj hi hr)⟩,
    h.below _ he (.via hj hi (.root ..))⟩

theorem Lower.transport (h : Lower m X L v s f A)
    (he : ∀ i < v, Reach m v s i → f i = g i) : Lower m X L v s g A :=
  ⟨h.high,h.size,fun i hi hr => by rw [← he i hi hr]; exact h.below i hi hr⟩

theorem Fit.transport (h : Fit m X L v s f A)
    (he : ∀ i, Reach m v s i → f i = g i) : Fit m X L v s g A :=
  ⟨h.toLower.transport fun i _ => he i,by rw [← he v (.root ..)]; exact h.top⟩

theorem Bad.transport (h : Bad m X L v s f)
    (he : ∀ i, Reach m v s i → f i = g i) : Bad m X L v s g := by
  rcases h with ⟨A,h,h'⟩|⟨A,B,ha,hb,ha',hb'⟩
  · exact .inl ⟨A,h.transport he,h'⟩
  · exact .inr ⟨A,B,ha.transport he,hb.transport he,ha',hb'⟩

theorem detect {x : ℝ} (h : Near x m n A) (hx : n ≤ X)
    (hv : n < v) (hl : v+L ≤ 2*n)
    (hf : ∀ i, Reach m v s i → ∃ z : ℤ, |f i - z - 2^(i-1)*x| ≤ u L) :
    Bad m X L v s f := by
  have hn := (h.limits _ h.last).1
  have hsize : #A ≤ X := by
    have ha : A ⊆ Ioc 0 X := fun i hi => mem_Ioc.mpr
      ⟨(Nat.zero_le m).trans_lt (h.limits _ hi).1,(h.limits _ hi).2.trans hx⟩
    simpa using card_le_card ha
  have good : ∀ i, Reach m v s i → agrees L i (f i) A := by
    intro i hi
    obtain ⟨hm,hd⟩ := hi.bounds (by omega)
    obtain ⟨z,hz⟩ := hf i hi
    have hu := anti (by omega : i+L ≤ 2*n)
    rw [uadd] at hu
    have hmul : (2:ℝ)^(i-1) * (2 * u i) = 1 := by
      have hh := ustep (i-1)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at hh
      rw [← hh]
      simp [u]
    have ht : (2:ℝ)^(i-1)*(amount A-x) ≤ u L := by
      calc
        _ ≤ 2^(i-1)*(2*(u i*u L)) := mul_le_mul_of_nonneg_left
          (by linarith [h.close,(approx (by omega : 0 < n)).2,hu]) (by positivity)
        _ = _ := by linear_combination u L * hmul
    have hp := mul_nonneg (by positivity : (0:ℝ) ≤ 2^(i-1)) (sub_nonneg.mpr h.above)
    refine ⟨z,abs_le.mpr ?_⟩
    rw [abs_le] at hz
    constructor <;> linarith [up L]
  exact .inl ⟨A,⟨⟨fun d hd => (h.limits d hd).1,hsize,fun i _ => good i⟩,
    good _ (.root ..)⟩,fun d hd => (h.limits d hd).2.trans_lt hv⟩

end Subsum
