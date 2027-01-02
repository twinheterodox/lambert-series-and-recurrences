module
public import OppositeCarries.Intervals

@[expose] public section

namespace OppositeCarries
open Finset Filter
open scoped Classical Topology
noncomputable section

variable {b D D' n k : ℕ} {x y : ℝ} {e a : Row}

lemma Valid.more (h : Valid D a) (hd : D ≤ D') : Valid D' a :=
  ⟨h.start,fun i => (h.bound i).trans hd⟩

lemma Strategy.more (h : Strategy b D k x) (hd : D ≤ D') : Strategy b D' k x := by
  obtain ⟨r,hr,hc⟩ := h
  exact ⟨r,fun e he => ⟨(hr e he).1.more hd,(hr e he).2⟩,hc⟩

structure Online (b D : ℕ) (x : ℝ) (r : Row → Row) : Prop where
  success : ∀ e, Message b e → Valid D (r e) ∧ read b (r e) = e ∧ value (r e) b = x
  causal : ∀ e e' n, Message b e → Message b e' → Before (n+1) e e' → r e n = r e' n

/-- A remainder that occurs after column n under a successful online rule. -/
def Live (b D n : ℕ) (y : ℝ) :=
  ∃ x r e, Online b D x r ∧ Message b e ∧ y = x - pref b (r e) n

lemma Strategy.live (h : Strategy b D 0 x) : Live b D 2 x := by
  obtain ⟨r,hr,hc⟩ := h
  have he : Message b (fun _ => 0) := ⟨fun _ _ => rfl,fun _ => Nat.zero_le _⟩
  exact ⟨x,r,_,⟨hr,hc⟩,he,by rw [pref_two (hr _ he).1,sub_zero]⟩

lemma Online.same {r : Row → Row} (hr : Online b D x r) (hb : 2 ≤ b) (he : Message b e)
    (ha : Valid D a) (hh : Before (n+1) a (r e)) : Before (n+1) (r (read b a)) a := by
  have hu := hh.read_eq (b:=b)
  rw [(hr.success e he).2.1] at hu
  intro i hi
  exact (hr.causal _ _ i (read_message hb ha) he (hu.mono (by omega))).trans (hh i hi).symm

lemma Live.common (h : Live b D n y) (hb : 2 ≤ b) (hd : b ≤ D+1) (hn : 2 ≤ n) :
    Common b D n y := by
  obtain ⟨x,r,e,hr,he,rfl⟩ := h
  apply intersection hb hd hn (hr.success e he).1
  intro u hu hh
  obtain ⟨hv,hv',hx⟩ := hr.success _ (read_message hb hu)
  exact ⟨_,hv,hv',hr.same hb he hu hh,hx⟩

lemma Live.next (h : Live b D n y) (hb : 2 ≤ b) (hd : b ≤ D+1) (hn : 2 ≤ n) (j : ℕ) :
    ∃ d ≤ D, d ≡ j [MOD b] ∧ Live b D (n+1) (y - d*w b (n+1)) := by
  obtain ⟨x,r,e,hr,he,rfl⟩ := h
  let u := fun i => if i < n+1 then r e i else j%b
  have hh : Before (n+1) u (r e) := fun _ hi => ite_eq_left hi
  have hu : Valid D u := by
    have hv := (hr.success e he).1
    refine ⟨fun i hi => (hh i (by omega)).trans (hv.start _ hi),?_⟩
    intro i
    dsimp [u]
    split
    · exact hv.bound _
    · have := Nat.mod_lt j (by omega : 0 < b)
      omega
  let v := r (read b u)
  have hm : Before (n+1) v u := hr.same hb he hu hh
  obtain ⟨hv,hv',_⟩ := hr.success _ (read_message hb hu)
  refine ⟨v (n+1),hv.bound _,?_,x,r,_,hr,read_message hb hu,?_⟩
  · have heq := mod_of_read (by omega : 0 < n+1) hm (congrFun hv' _)
    have hj : u (n+1) = j%b := ite_eq_right (by omega)
    rw [hj] at heq
    exact heq.trans (Nat.mod_mod j b)
  · have heq : pref b v n = pref b (r e) n :=
      pref_congr fun i hi => (hm i (by omega)).trans (hh i (by omega))
    rw [pref_step,heq,sub_add_eq_sub_sub]

def cap (b : ℕ) := b^2+b-2

lemma cap_le (hb : 2 ≤ b) : b ≤ cap b + 1 := by
  unfold cap
  have : 1 ≤ b^2 := by nlinarith
  omega

lemma cap_cast (hb : 2 ≤ b) : (cap b:ℝ)+1-b = (b:ℝ)^2-1 := by
  rw [cap,Nat.cast_sub (by nlinarith : 2 ≤ b^2+b)]
  push_cast
  ring

lemma Live.test (h : Live b (cap b) n y) (hb : 2 ≤ b) (hn : 2 ≤ n) :
    scale b n < y ∧ y < ((b:ℝ)^2-1)*w b (n+1)+((b:ℝ)+1)*b*w b (n+2) := by
  obtain ⟨h₁,h₂⟩ := h.common hb (cap_le hb) hn
  refine ⟨(width_gt hb n).trans_le h₁,?_⟩
  rw [cap_cast hb,mass_step hb n,mass_step hb (n+1)] at h₂
  have hw := width_lt hb (by omega : 0 < n+2)
  unfold width at hw
  linarith only [h₂, mul_lt_mul_of_pos_left hw (show 0 < (b:ℝ)+1 by positivity)]

lemma Live.force (h : Live b (cap b) n y) (hb : 2 ≤ b) (hn : 2 ≤ n) (d : ℕ)
    (hl : d < b ∨ ((b:ℝ)^2-1)*w b (n+2)+((b:ℝ)+1)*b*w b (n+3) ≤
      y-((d:ℝ)-b)*w b (n+1))
    (hu : y-((d:ℝ)+b)*w b (n+1) ≤ scale b (n+1)) :
    Live b (cap b) (n+1) (y-d*w b (n+1)) := by
  obtain ⟨i,_,he,hi⟩ := h.next hb (cap_le hb) hn d
  obtain ⟨h₁,h₂⟩ := hi.test hb (by omega)
  rcases lt_trichotomy i d with hh|rfl|hh
  · have ht := separate he hh
    have ht' : (i:ℝ)+b ≤ d := by exact_mod_cast ht
    rcases hl with hl|hl
    · omega
    · linarith [mul_le_mul_of_nonneg_right ht' (w_pos hb (by omega : 0 < n+1)).le]
  · exact hi
  · have ht : (d:ℝ)+b ≤ i := by exact_mod_cast separate he.symm hh
    linarith [mul_le_mul_of_nonneg_right ht (w_pos hb (by omega : 0 < n+1)).le]

lemma Live.miss (h : Live b (cap b) n y) (hb : 2 ≤ b) (hn : 2 ≤ n) (d : ℕ)
    (hl : ((b:ℝ)^2-1)*w b (n+2)+((b:ℝ)+1)*b*w b (n+3) ≤ y-d*w b (n+1))
    (hu : y-((d:ℝ)+b)*w b (n+1) ≤ scale b (n+1)) : False := by
  obtain ⟨i,_,he,hi⟩ := h.next hb (cap_le hb) hn d
  obtain ⟨h₁,h₂⟩ := hi.test hb (by omega)
  rcases le_or_gt i d with hh|hh
  · have ht : (i:ℝ) ≤ d := by exact_mod_cast hh
    linarith [mul_le_mul_of_nonneg_right ht (w_pos hb (by omega : 0 < n+1)).le]
  · have ht : (d:ℝ)+b ≤ i := by exact_mod_cast separate he.symm hh
    linarith [mul_le_mul_of_nonneg_right ht (w_pos hb (by omega : 0 < n+1)).le]

end
end OppositeCarries
