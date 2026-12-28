module
public import Carries.Definitions
public import Carries.Law

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open scoped Classical

def unit (a b : ℕ) {h : ℕ} (i : Fin h) : Space h a b :=
  (0,fun j => if i = j then 1 else 0)

variable {h : ℕ} (a b : ℕ) [NeZero a] {t : Fin h → ℕ} (ht : Function.Injective t)

def law (ht : Function.Injective t) : Law (Fin h) (Space h a b) where
  a := a
  pos := NeZero.pos a
  start m := (↑(m+1:ℕ),0)
  cycle := by intro m; simp
  off := t
  inj := ht
  e := unit a b

lemma bump_value (p m : ℕ) :
    (law a b ht).bump p m = (0, fun i => if p ∣ m+1+t i then 1 else 0) := by
  apply Prod.ext
  · simp [Law.bump,law,Prod.fst_sum,apply_ite Prod.fst,unit]
  funext i
  simp only [Law.bump,Prod.snd_sum,Finset.sum_apply]
  rw [sum_eq_single i]
  · by_cases hj : p ∣ m+1+(law a b ht).off i
    · rw [ite_eq_left hj, ite_eq_left (show p ∣ m+1+t i from hj)]; simp [law,unit]
    rw [ite_eq_right hj, ite_eq_right (show ¬ p ∣ m+1+t i from hj)]; rfl
  · intro j _ hj
    split <;> simp [law,unit,hj]
  simp

lemma finite_stamp (s : Finset ℕ) (m : ℕ) :
    (law a b ht).vector s m = stamp a b t s m := by
  simp only [Law.vector,bump_value]
  apply Prod.ext
  · simp [law,stamp,Prod.fst_sum]
  funext i
  simp only [law,stamp,Prod.snd_add,Prod.snd_sum,Pi.add_apply,Pi.zero_apply,zero_add,
    Finset.sum_apply]
  rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  congr 2
  ext d
  simp [Nat.mem_divisors,and_comm]

lemma locked_stamp {S : ℕ → Finset ℕ} {P : ℕ → ℕ} (hs : Tower S P)
    {X k m : ℕ} (hk : 2*X < P k) (hx : (law a b ht).top ≤ X) (hm : m < X) :
    (law a b ht).vector (S k) m = stamp a b t (unionOf S) m := by
  rw [finite_stamp]
  refine Prod.ext rfl (funext fun i => ?_)
  have hi : t i ≤ X := ((law a b ht).bound i).trans hx
  have hc : count ↑(S k) (m+1+t i) = count (unionOf S) (m+1+t i) := by
    unfold count
    congr 1
    ext d
    simp only [mem_filter, and_congr_right_iff]
    intro hd
    have he := Nat.le_of_dvd (Nat.mem_divisors.mp hd).2.bot_lt (Nat.mem_divisors.mp hd).1
    exact ⟨fun h => in_union S k h, hs.lock k (by omega)⟩
  exact congrArg (Nat.cast : ℕ → ZMod b) hc

end Carries
