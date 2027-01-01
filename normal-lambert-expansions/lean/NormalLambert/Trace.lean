module
public import NormalLambert.Compute
@[expose] public section
namespace NormalLambert
open Finset
open scoped Classical
noncomputable section

variable {a c d f g p : Row} {n i j k q b m L l r s v : ℕ} {x y : ℝ}

def Apart (c d : Row) (i : ℕ) : Prop := ∀ j, j ≠ i → c j = d j

def Trace (L i n : ℕ) : Prop := ∃ r : ℕ, 1 ≤ r ∧ n ≤ r*i ∧ r*i+L ≤ n+2*r*L

lemma direct (hj : j ≤ L) : Trace L (n+j) n :=
  ⟨1,le_rfl,by omega,by simp;omega⟩

lemma trace_up (h : Trace L i s) (hj : j ≤ L) (hr : 2 ≤ r) (he : n+j = s*r) :
    n ≤ (r*h.choose)*i ∧ (r*h.choose)*i+L ≤ n+2*(r*h.choose)*L := by
  have hu := h.choose_spec.2
  have h₁ := Nat.mul_le_mul_left r hu.1
  have h₂ := Nat.mul_le_mul_left r hu.2
  constructor <;> nlinarith [Nat.mul_le_mul_right L hr]

lemma influence (hm : L ≤ m) (h : Apart c d i)
    (hne : predict b m L x p c n ≠ predict b m L x p d n) : Trace L i n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_contra hn
    apply hne
    by_cases he : n ≤ m
    · rw [predict_start he,predict_start he]
    rw [predict_next hm (by omega),predict_next hm (by omega)]
    congr 2
    apply sum_congr rfl
    intro j hj
    have hj' := Nat.le_of_lt_succ (mem_range.mp hj)
    have hn' : n+j ≠ i := by rintro rfl;exact hn (direct hj')
    unfold coeff
    rw [h _ hn']
    congr 3
    apply sum_congr rfl
    intro u hu
    obtain ⟨r,hr,he'⟩ := factor hu
    have hh : ¬Trace L i u := by
      intro ht
      exact hn ⟨_,Nat.mul_pos (by omega) ht.choose_spec.1,trace_up ht hj' hr he'⟩
    have hd : u ≠ i := by rintro rfl;exact hh (direct (j:=0) (by omega))
    have hp : predict b m L x p c u = predict b m L x p d u :=
      by_contra fun h' => hh (ih u (before (by omega) hj' hu) h')
    rw [joinRow,joinRow,h _ hd,hp]

def assembled (b m L : ℕ) (x : ℝ) (p c : Row) : Row :=
  joinRow b (predict b m L x p c) c

lemma unchanged (hm : L ≤ m) (h : Apart c d i) (ht : ¬Trace L i n) :
    assembled b m L x p c n = assembled b m L x p d n := by
  have h₁ : n ≠ i := by rintro rfl;exact ht (direct (j:=0) (by omega))
  have h₂ : predict b m L x p c n = predict b m L x p d n :=
    by_contra fun h' => ht (influence hm h h')
  rw [assembled,assembled,joinRow,joinRow,h₂,h _ h₁]

lemma far (hL : 0 < L) (hl : 8*L < l) (hj : j ≤ L)
    (hu : s ∈ (l+j).properDivisors) : ¬Trace L (l+1) s := by
  obtain ⟨r,hr,he⟩ := factor hu
  rintro ⟨u,hu',_,hh⟩
  have h₁ := Nat.mul_le_mul_left s hr
  have h₂ := Nat.mul_le_mul_right (l+1-2*L) hu'
  rw [Nat.mul_sub] at h₂
  nlinarith

structure Isolates (L r l : ℕ) : Prop where
  positive : 0 < L
  prime : r.Prime
  wide : 3*L < r
  large : 8*r*L < l

lemma Isolates.unique (h : Isolates L r l) (_hu : 1 ≤ s)
    (ha : r*l ≤ s*(l+1)) (hc : s*(l+1) ≤ r*l+2*L+2*s*L) : s = r := by
  have hr := h.prime.two_le
  have hl := h.positive
  have hh := h.large
  have h₁ : 8*L < l := by nlinarith
  rcases lt_trichotomy s r with he|he|he
  · nlinarith [Nat.mul_le_mul_right l he]
  · exact he
  · have ht := Nat.mul_le_mul_right (l-2*L) he
    rw [Nat.mul_sub,Nat.mul_sub] at ht
    have h₃ := Nat.mul_le_mul_left s (show 2*L ≤ l by omega)
    have h₄ := Nat.mul_le_mul_left (r+1) (show 2*L ≤ l by omega)
    have hh₁ := Nat.sub_add_cancel h₃
    have hh₂ := Nat.sub_add_cancel h₄
    rw [Nat.succ_eq_add_one] at ht
    nlinarith

lemma Isolates.branch (h : Isolates L r l) (hw : r*l ≤ n) (hw' : n ≤ r*l+L)
    (hj : j ≤ L) (hu : s ∈ (n+j).properDivisors) (ht : Trace L (l+1) s) :
    n = r*l ∧ j = 0 ∧ s = l := by
  obtain ⟨u,hu',he⟩ := factor hu
  have hp := ht.choose_spec.1
  have ⟨h₁,h₂⟩ := trace_up ht hj hu' he
  have h₃ := h.unique (show 1 ≤ u*ht.choose from Nat.mul_pos (by omega) hp)
    (hw.trans h₁) (by omega)
  have h₄ : u ∣ r := ⟨ht.choose,h₃.symm⟩
  have h₅ : u = r := ((Nat.dvd_prime h.prime).mp h₄).resolve_left (by omega)
  subst u
  have h₆ : s = l := by
    have hr := h.wide
    rcases lt_trichotomy s l with hh|hh|hh
    · nlinarith
    · exact hh
    · nlinarith [Nat.mul_le_mul_right r hh]
  subst s
  rw [mul_comm l] at he
  exact ⟨by omega,by omega,rfl⟩

end
end NormalLambert
