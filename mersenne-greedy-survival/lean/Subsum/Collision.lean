module
public import Subsum.Harmonic

@[expose] public section

noncomputable section
namespace Subsum
open Finset

open scoped Classical
variable {D G m L N h u : ℕ} {C : ℝ}

theorem thin_gate {P : Prop} {f : ℕ → Prop} (hf : P → Thin f C) :
    Thin (fun v => P ∧ f v) (flag P * C) := by
  by_cases hp : P
  · rw [flag,ite_eq_left hp,one_mul]
    exact (hf hp).weaken (fun _ h => h.2) le_rfl
  · simp only [hp,false_and,flag,ite_false,zero_mul]
    exact ⟨fun _ => flag_nn _,le_rfl,fun _ => by simp [flag]⟩

def lost (D G L m u v : ℕ) := exceptional D G L m u ∧
  ∃ e ∈ range (G*L+1), e ≤ v ∧ u ≤ v+e ∧ (v+e)%u = 0

theorem lost_mass (D G L m : ℕ) (hp : 0 < u) :
    Thin (lost D G L m u) (((G:ℝ)*L+1)*2*(flag (exceptional D G L m u)/u)) := by
  have hs (e : ℕ) (_ : e ∈ range (G*L+1)) :
      Thin (fun v => e ≤ v ∧ u ≤ v+e ∧ (v+e)%u = 0) (2/u) := by
    simpa [show (1:ℝ)+1=2 by norm_num] using remainder hp Nat.one_pos e 0
  have h := thin_const hs
  rw [card_range] at h
  push_cast at h
  unfold lost
  rw [show ((G:ℝ)*L+1)*2*(flag (exceptional D G L m u)/u) =
    flag (exceptional D G L m u) * (((G:ℝ)*L+1)*(2/u)) by ring]
  exact thin_gate (fun _ => h)

def sites (m L N u : ℕ) :=
  (Icc 1 N).filter (fun w => m < u ∧ u ≤ N ∧ Reach m u L w)

theorem site_mem {w : ℕ} (hu : m < u) (hn : u ≤ N) (hw : Reach m u L w) :
    w ∈ sites m L N u :=
  mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_lt_of_lt (hw.bounds hu).1,
    (hw.bounds hu).2.trans hn⟩,hu,hn,hw⟩

theorem site_mass (h : Control (rel m L N) C) : Mass (fun u => (#(sites m L N u):ℝ)) C := by
  have hh : Mass (fun _ => 1) 1 := ⟨fun _ => zero_le_one,zero_le_one,fun V => by simp⟩
  have he := h.bound hh (Icc 1 N)
  rw [mul_one] at he
  have hx : total (rel m L N) (Icc 1 N) (fun _ => 1) = fun u => (#(sites m L N u):ℝ) := by
    funext u
    simp only [total,rel,mul_one]
    simp [sites]
  rw [hx] at he
  exact he

def normal (D G L m N u v : ℕ) :=
  (m < u ∧ ¬exceptional D G L m u) ∧
    ∃ w ∈ sites m L N u, ∃ t ∈ range (2*L+1), slot D G L u (w+t) v

theorem normal_mass (hg : 0 < G) (hs : G*L ≤ m) (hd : m < D) (N u : ℕ) :
    Thin (normal D G L m N u) (((2*L+1:ℝ)*2/G)*((#(sites m L N u):ℝ)/u)) := by
  rw [show (2*L+1:ℝ)*2/G*((#(sites m L N u):ℝ)/u) =
    (#(sites m L N u):ℝ) * ((↑(#(range (2*L+1))):ℝ)*(2/((G:ℝ)*u))) by
      rw [card_range]; push_cast; ring]
  let A := (#(sites m L N u):ℝ) * ((↑(#(range (2*L+1))):ℝ)*(2/((G:ℝ)*u)))
  unfold normal
  refine (thin_gate (P:= m < u ∧ ¬exceptional D G L m u) (C:=A) ?_).relax
    (mul_le_of_le_one_left (by unfold A; positivity) (by unfold flag; split <;> norm_num))
  intro hu
  have hp := Nat.zero_lt_of_lt hu.1
  refine thin_const fun w _ => thin_const fun t _ => ?_
  refine thin_of_card (by positivity) fun V => ?_
  have hh := bucket hu.1 hu.2 hg hs hd V (w+t)
  refine (Nat.cast_le (α:=ℝ) |>.mpr hh).trans ((cast_div_upper _ (Nat.mul_pos hg hp)).trans_eq ?_)
  push_cast
  ring

end Subsum
