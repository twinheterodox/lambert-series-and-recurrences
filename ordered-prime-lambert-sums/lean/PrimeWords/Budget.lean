module

public import PrimeWords.Tail

@[expose] public section
noncomputable section
namespace PrimeWords
open Finset


def span (K d R : ℕ) := 1000*(K+1)+d+R
def budget (W C K d R : ℕ) := (W+C)*span K d R^(d+R)

theorem span_pos (K d R : ℕ) : 0 < span K d R := by unfold span;omega

theorem focus_bound {d t : ℕ} (K W C R : ℕ) (hd : 0 < d) (ht : 0 < t) :
    let B := 1000*(K+1)
    W*(B*(B+(d+R)*t)^(d-1))+B^R*C ≤ budget W C K d R*t^(d-1) := by
  intro B
  let L := span K d R
  have hl : 0 < L := span_pos ..
  have hb : B ≤ L := by unfold L span B;omega
  have hh : B+(d+R)*t ≤ L*t := by
    have he : L = B+(d+R) := by unfold L span B;omega
    rw [he,add_mul B]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right B ht) _
  have h1 : B*(B+(d+R)*t)^(d-1) ≤ L^(d+R)*t^(d-1) := by
    calc
      _ ≤ L*(L*t)^(d-1) := Nat.mul_le_mul hb (Nat.pow_le_pow_left hh _)
      _ = L^(1+(d-1))*t^(d-1) := by rw [mul_pow,pow_add,pow_one,mul_assoc]
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hl (by omega))
  have h2 : B^R ≤ L^(d+R)*t^(d-1) :=
    (Nat.pow_le_pow_left hb _).trans ((Nat.pow_le_pow_right hl (by omega : R ≤ d+R)).trans
      (Nat.le_mul_of_pos_right _ (pow_pos ht _)))
  refine (Nat.add_le_add (Nat.mul_le_mul_left W h1) (Nat.mul_le_mul_right C h2)).trans ?_
  unfold budget L
  exact le_of_eq (by ring)

theorem late_bound (j K W C d R : ℕ) :
    let X := span K d R*(j+1)
    W*X^d+X^R*C ≤ budget W C K d R*(j+1)^(d+R) := by
  intro X
  have hx : 0 < X := Nat.mul_pos (span_pos ..) (by omega)
  have h1 := Nat.pow_le_pow_right hx (by omega : d ≤ d+R)
  have h2 := Nat.pow_le_pow_right hx (by omega : R ≤ d+R)
  refine (Nat.add_le_add (Nat.mul_le_mul_left W h1) (Nat.mul_le_mul_right C h2)).trans ?_
  unfold budget X
  rw [mul_pow]
  exact le_of_eq (by ring)

theorem one_row {s K H : ℕ} (ax : Axis s K H) (a : Fin s → ℤ) (j U V : ℕ) (y : ℤ)
    (h : ∀ i, ¬(j = 0 ∧ i = ax.c) → |a i| ≤ V)
    (h' : j = 0 → |a ax.c-y| ≤ U) :
    |(∑ i, ax.ε i*a i) - (if j = 0 then y else 0)| ≤ (((if j = 0 then U else 0)+s*V:ℕ):ℤ) := by
  let v (i : Fin s) := if i = ax.c then (if j = 0 then y else 0) else 0
  have he : ∑ i, v i = if j = 0 then y else 0 := by simp [v]
  rw [← he,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  refine (sum_le_sum (g:=fun i => (if i = ax.c then (if j = 0 then (U:ℤ) else 0) else 0)+V)
    (fun i _ => ?_)).trans ?_
  · by_cases hi : i = ax.c
    · subst i
      by_cases hj : j = 0
      · simp only [v,ax.origin.2,one_mul,hj,↓reduceIte]
        have := h' hj
        omega
      · simpa [v,ax.origin.2,hj] using h _ (fun hh => hj hh.1)
    · have ht : |ax.ε i| = 1 := by rcases ax.units i with he|he <;> simp [he]
      simpa [v,hi,abs_mul,ht] using h i (fun hh => hi hh.2)
  · simp [sum_add_distrib,apply_ite]


namespace Weights

variable {α : Type} [DecidableEq α] {w : Weights α}
  {s K H R C Y P r t d b : ℕ} {A : ArrayData s K H} {m : Fin s → ℕ}
  {f : ℕ → ℤ} {χ : ℕ → Option α}

theorem degree.row (h : w.degree d) (hd : 0 < d) (ht : 0 < t)
    (hh : A.Safe f R C r P Y K m) (hc : #A.stock+(d+R)*t ≤ H)
    (hp : #P.primeFactors ≤ (d+R)*t) (χ : ℕ → Option α) (j : ℕ) :
    |weighted A.r.ε m (w.digit χ f) (K+1+j) - (if j = 0 then w.digit χ f P else 0)| ≤
      (((if j = 0 then budget w.cost C K d R*t^(d-1) else 0) +
        s*(budget w.cost C K d R*(j+1)^(d+R)):ℕ):ℤ) := by
  apply one_row A.r (fun i => w.digit χ f (m i+(K+1+j)))
  · intro i hi
    have hg := hh.trial.late hh.placed ((Nat.add_le_add_left hp _).trans hc)
      (k:=K+1+j) (i:=i) (by omega) (fun he => hi ⟨by omega,he.2⟩)
    have he : #(m i+(K+1+j)).primeFactors + 1 ≤ span K d R*(j+1) := by
      unfold span
      nlinarith
    apply (h.bounded hh.sparse χ he).trans
    exact_mod_cast late_bound j K w.cost C d R
  · rintro rfl
    rw [Nat.add_zero]
    apply (h.focus (χ:=χ) hh (B:=1000*(K+1)) (by omega) hp).trans
    exact_mod_cast focus_bound K w.cost C R hd ht

theorem degree.estimate (h : w.degree d) (hd : 0 < d) (ht : 0 < t)
    (sy : Synchronized χ d K A.r.proj A.q A.f)
    (hh : A.Safe f R C r P Y K m) (hc : #A.stock+(d+R)*t ≤ H)
    (hp : #P.primeFactors ≤ (d+R)*t) {Y' : ℕ} {m' : Fin s → ℕ}
    (gg : A.Safe f R C r 1 Y' K m') (hb : 2 ≤ b) (ha : AllWhole b (w.digit χ f)) :
    ∃ z : ℤ, |(b:ℝ)^(K+1)*z - ((w.digit χ f P:ℝ) - w.digit χ f 1)| ≤
      2*(budget w.cost C K d R:ℝ)*((t:ℝ)^(d-1)+s*price (d+R)) := by
  let B := budget w.cost C K d R
  have hx := ha.weighted_diff A.r.ε m m'
  have he (k : ℕ) (hk : 0 < k) (hu : k ≤ K) :
      weighted A.r.ε m (w.digit χ f) k - weighted A.r.ε m' (w.digit χ f) k = 0 := by
    simpa only [weighted,mul_sub,sum_sub_distrib] using h.early sy hh gg hk hu
  suffices ∃ z : ℤ, |(b:ℝ)^(K+1)*z - (↑(w.digit χ f P - w.digit χ f 1):ℝ)| ≤
      ↑(2*(B*t^(d-1)):ℕ)+(↑(2*(s*B):ℕ):ℝ)*price (d+R) by
    obtain ⟨z,hz⟩ := this
    refine ⟨z,?_⟩
    rw [Int.cast_sub] at hz
    refine hz.trans (le_of_eq ?_)
    unfold B
    push_cast
    ring
  apply hx.close hb he
  intro j
  have ha := h.row hd ht hh hc hp χ j
  have hb' := h.row hd ht gg hc (by simp) χ j
  have hab := (abs_sub _ _).trans (add_le_add ha hb')
  convert hab using 1
  · split <;> ring
  · unfold B
    split <;> push_cast <;> ring

end Weights

end PrimeWords
