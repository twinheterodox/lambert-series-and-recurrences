module

public import PrimeWords.Hits
public import PrimeWords.Guards
public import PrimeWords.Size

@[expose] public section
noncomputable section
namespace PrimeWords
open Finset


variable {α : Type} [DecidableEq α]

structure Weights (α : Type) where
  I : Finset (List α)
  c : List α → ℤ

namespace Weights

variable (w : Weights α)

def degree (d : ℕ) := ∀ x ∈ w.I, x.length ≤ d
def cost := ∑ x ∈ w.I, (w.c x).natAbs
def poly (v : List α) := ∑ x ∈ w.I, w.c x * (hits v x:ℤ)
def digit (χ : ℕ → Option α) (f : ℕ → ℤ) (y : ℕ) :=
  w.poly (word χ y.primeFactors) + contribution f y

theorem agree {d : ℕ} (h : w.degree d) {u v : List α} (hm : Match d u v) :
    w.poly u = w.poly v :=
  sum_congr rfl fun x hx => by rw [hm x (h x hx)]

omit [DecidableEq α] in
theorem cost_bound {F : List α → ℤ} {N : ℕ} (h : ∀ x ∈ w.I, |F x| ≤ (N:ℤ)) :
    |∑ x ∈ w.I, w.c x * F x| ≤ ((w.cost*N:ℕ):ℤ) := by
  unfold cost
  rw [sum_mul,Nat.cast_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro x hx
  rw [abs_mul,Nat.cast_mul,Int.natCast_natAbs]
  exact mul_le_mul_of_nonneg_left (h _ hx) (abs_nonneg _)

variable {w} {d X : ℕ}

theorem degree.size (h : w.degree d) {x : List α} (hl : x.length ≤ X) (hp : 0 < X) :
    |w.poly x| ≤ ((w.cost*X^d:ℕ):ℤ) := by
  apply w.cost_bound
  intro y hy
  rw [abs_of_nonneg (by positivity)]
  exact_mod_cast hits_cap (h y hy) hl hp

theorem degree.diff (h : w.degree d) {x u v : List α}
    (hl : u.length+x.length+v.length ≤ X) (hp : 0 < X) :
    |w.poly (u++x++v) - w.poly x| ≤
      ((w.cost*((u.length+v.length)*X^(d-1)):ℕ):ℤ) := by
  unfold poly
  rw [← sum_sub_distrib]
  simp only [← mul_sub]
  apply w.cost_bound
  exact fun y hy => sandwich_diff (h _ hy) hl hp

theorem degree.bounded (h : w.degree d) {R C : ℕ} {f : ℕ → ℤ} (hf : Sparse f R C)
    (χ : ℕ → Option α) {y : ℕ} (hy : #y.primeFactors + 1 ≤ X) :
    |w.digit χ f y| ≤ ((w.cost*X^d+X^R*C:ℕ):ℤ) := by
  have hl := h.size ((word_length χ _).trans ((Nat.le_succ _).trans hy)) (by omega)
  have hb := Nat.mul_le_mul_right C (Nat.pow_le_pow_left hy R)
  have ht : |contribution f y| ≤ ((X^R*C:ℕ):ℤ) := by
    apply (hf.size _).trans
    rw [← Nat.cast_mul]
    exact_mod_cast hb
  exact (abs_add_le _ _).trans (by rw [Nat.cast_add];exact add_le_add hl ht)

variable {s K H R C Y P r : ℕ} {A : ArrayData s K H} {m : Fin s → ℕ}
  {f : ℕ → ℤ} {χ : ℕ → Option α}

theorem degree.focus (h : w.degree d) (hh : A.Safe f R C r P Y K m)
    {B M : ℕ} (hb : 300*(K+(K+1)+1)+1 ≤ B) (hm : #P.primeFactors ≤ M) :
    |w.digit χ f (A.center m) - w.digit χ f P| ≤
      ((w.cost*(B*(B+M)^(d-1))+B^R*C:ℕ):ℤ) := by
  obtain ⟨u,v,he,hl⟩ := hh.ordered χ
  have hlen := (word_length χ _).trans hm
  have ht := h.diff (u:=u) (v:=v) (x:=word χ P.primeFactors)
    (X:=B+M) (by omega) (by omega)
  have ht' : |w.poly (u++word χ P.primeFactors++v) - w.poly (word χ P.primeFactors)| ≤
      ((w.cost*(B*(B+M)^(d-1)):ℕ):ℤ) := by
    apply ht.trans
    exact_mod_cast Nat.mul_le_mul_left w.cost (Nat.mul_le_mul_right ((B+M)^(d-1)) (by omega :
      u.length+v.length ≤ B))
  have hu : |contribution (away P.primeFactors f) (A.center m)| ≤ ((B^R*C:ℕ):ℤ) := by
    apply (hh.sparse.away_size _ _).trans
    rw [← Nat.cast_mul]
    have := hh.short
    exact_mod_cast Nat.mul_le_mul_right C (Nat.pow_le_pow_left (show
      #((A.center m).primeFactors \ P.primeFactors)+1 ≤ B by omega) R)
  unfold digit
  rw [he,hh.extra,show ∀ a b c e : ℤ, a+(c+e)-(b+c) = a-b+e by intros;ring,Nat.cast_add]
  exact (abs_add_le _ _).trans (add_le_add ht' hu)

theorem degree.early (h : w.degree d)
    (sy : Synchronized χ d K A.r.proj A.q A.f)
    (hh : A.Safe f R C r P Y K m) {P' Y' : ℕ} {m' : Fin s → ℕ}
    (gg : A.Safe f R C r P' Y' K m') {k : ℕ} (hk : 0 < k) (hu : k ≤ K) :
    ∑ i, A.r.ε i * (w.digit χ f (m i+k) - w.digit χ f (m' i+k)) = 0 := by
  apply A.r.equal_sum k hk hu
  intro i j he
  have ha := w.agree h (hh.trial.order hh.placed hh.ymax hh.wide sy hk hu i j he)
  have hb := w.agree h (gg.trial.order gg.placed gg.ymax gg.wide sy hk hu i j he)
  have hc := hh.change gg hk hu i j he
  unfold digit
  omega

end Weights

end PrimeWords
