module
public import NormalLambert.Path
@[expose] public section
namespace NormalLambert
open LargeBases Filter
open scoped Classical Topology
noncomputable section

variable {a c f g : Row} {n i j k q b m : ℕ} {x r : ℝ}

lemma overlap (hb : 2 ≤ b) (hk : 2 ≤ k) (hi : 0 < i) :
    w b i + scale b (i+1) ≤ width b (b*k) i := by
  have ht := width_gt hb i
  have h₁ := w_gt hb (Nat.succ_pos i)
  have h₂ := w_est hb hi
  have h₃ := mass_pos hb (i+1)
  have h₄ : 2*((b:ℝ)-1)+1 ≤ ((b*k:ℕ):ℝ)-1 := by
    have : (2:ℝ) ≤ k := by exact_mod_cast hk
    push_cast
    nlinarith
  have h₅ := mul_le_mul_of_nonneg_right h₄ (mass_pos hb i).le
  unfold width at *
  change scale b (i+1) < _ at h₁
  linarith [mass_step hb i]

lemma inside_prefix (hb : 2 ≤ b) (hk : 2 ≤ k)
    (hr : 2*r ≤ scale b (m+1)) (hx : r ≤ x) (hu : x+r ≤ width b (b*k) 0) :
    ∃ f, Digits (b*k) f ∧ r ≤ x - pref b f m ∧ x - pref b f m + r ≤ width b (b*k) m := by
  have hq := base_mul hb hk
  suffices ∀ n ≤ m, ∃ f, Digits (b*k) f ∧ r ≤ x - pref b f n ∧
      x - pref b f n + r ≤ width b (b*k) n from this m le_rfl
  intro n hn
  induction n with
  | zero =>
    refine ⟨fun _ => 0,⟨rfl,fun _ => show 0 < b*k by omega⟩,?_⟩
    simp only [pref,Finset.sum_range_succ,Finset.sum_range_zero,Nat.cast_zero,zero_mul,
      add_zero,sub_zero]
    exact ⟨hx,hu⟩
  | succ n ih =>
    obtain ⟨f,hf,hl,hh⟩ := ih (by omega)
    have ho := overlap hb hk (Nat.succ_pos n)
    have h := scale_anti hb (show n+1+1 ≤ m+1 by omega)
    rw [width_step hb] at hh
    obtain ⟨j,hj,h₁,h₂⟩ := tile (show 0 < b*k by omega) (w_pos hb (Nat.succ_pos n))
      (z:=width b (b*k) (n+1)-2*r) (by linarith) (sub_nonneg.mpr hl) (by linarith)
    refine ⟨_,hf.write (Nat.succ_pos n) hj,?_⟩
    rw [pref_write]
    constructor <;> linarith

lemma free_overlap (hb : 2 ≤ b) (hk : 2 ≤ k) (hm : 4*scale b m ≤ 1) (hi : m < i) :
    b*w b i + scale b (m+1)/2 ≤ width b b m + b*width b k i := by
  have hp := one_lt hb
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have hl : scale b (i+1) ≤ width b k i := by
    have hv : scale b (i+1) < w b (i+1) := w_gt hb (Nat.succ_pos i)
    unfold width
    nlinarith [mass_pos hb i,mass_step hb i,mass_pos hb (i+1)]
  have ht := scale_anti hb (show m+1 ≤ i from hi)
  have h₁ : (b:ℝ)*scale b i ≤ scale b m := by
    rw [← scale_succ hb m]
    exact mul_le_mul_of_nonneg_left ht (by positivity)
  have h₂ : b * (2 * scale b i ^ 2) ≤ scale b i / 2 := by
    nlinarith [mul_le_mul_of_nonneg_right (show 4*((b:ℝ)*scale b i) ≤ 1 by linarith)
      (scale_pos hb i).le]
  have h₃ := (w_est hb (show 0 < i by omega)).2
  linarith [mul_le_mul_of_nonneg_left h₃ (Nat.cast_nonneg (α:=ℝ) b),
    width_gt hb m,scale_succ hb m,scale_succ hb i,
    mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α:=ℝ) b),
    mul_le_mul_of_nonneg_left ht (show 0 ≤ (b:ℝ)-1 by linarith)]

def enters (b m : ℕ) (x : ℝ) (a c : Row) : Prop :=
  0 ≤ x - b*value c b - pref b a m ∧ x - b*value c b - pref b a m ≤ width b b m

lemma enter (hb : 2 ≤ b) (hk : 2 ≤ k) (hm : 4*scale b m ≤ 1)
    (hx : scale b (m+1)/4 ≤ x) (hu : x+scale b (m+1)/4 ≤ width b (b*k) 0)
    (ht : b*width b k (m+n) ≤ scale b (m+1)/4) :
    ∃ a c, Digits b a ∧ Digits k c ∧
      ∀ d, Digits k d → cut (m+n) d = cut (m+n) c → enters b m x a d := by
  let r := scale b (m+1)/4
  have hr : 2*r ≤ scale b (m+1) := by unfold r; linarith [scale_pos hb (m+1)]
  obtain ⟨f,hf,hl,hh⟩ := inside_prefix hb hk hr hx hu
  obtain ⟨a,c,ha,hc,rfl⟩ := decompose hb hf
  rw [pref_join] at hl hh
  let P (i : ℕ) (d : Row) := r ≤ x - pref b a m - b*pref b d i ∧
    x - pref b a m - b*pref b d i + r ≤ width b b m + b*width b k i
  have h : P m c := by
    have e : width b (b*k) m = width b b m + b*width b k m := by
      unfold width
      push_cast
      ring
    unfold P
    constructor <;> linarith
  have congr (i d e) (_ : Digits k d) (_ : Digits k e) (he : cut i d = cut i e) :
      P i d → P i e := by
    unfold P
    rw [pref_congr (b:=b) (cut_eq.mp he)]
    exact id
  have step (i : ℕ) (hi : m ≤ i) (d : Row) (_ : Digits k d) (hd : P i d) :
      ∃ j < k, P (i+1) (Function.update d (i+1) j) := by
    have ho := free_overlap hb hk hm (show m < i+1 by omega)
    have he : 2*r = scale b (m+1)/2 := by unfold r;ring
    obtain ⟨hl',hh'⟩ := hd
    rw [width_step hb k i] at hh'
    obtain ⟨j,hj,h₁,h₂⟩ := tile (show 0 < k by omega)
      (mul_pos (show (0:ℝ) < b by linarith [one_lt hb]) (w_pos hb (Nat.succ_pos i)))
      (z:=width b b m + b*width b k (i+1)-2*r) (by linarith) (sub_nonneg.mpr hl') (by linarith)
    refine ⟨j,hj,?_⟩
    unfold P
    rw [pref_write]
    constructor <;> linarith
  obtain ⟨d,hd,_,hd'⟩ := path P hc h congr step
  refine ⟨a,d,ha,hd,?_⟩
  intro e h₁ h₂
  obtain ⟨h₃,h₄⟩ := hd' (m+n) (by omega)
  have h₅ := pref_error hb h₁.2 (m+n)
  rw [pref_congr (b:=b) (cut_eq.mp h₂)] at h₅
  change (b:ℝ)*width b k (m+n) ≤ r at ht
  have hp := Nat.cast_nonneg (α:=ℝ) b
  constructor <;> linarith [mul_nonneg hp h₅.1,mul_le_mul_of_nonneg_left h₅.2 hp]

end
end NormalLambert
