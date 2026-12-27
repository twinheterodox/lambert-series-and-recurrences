module
public import Typical.Contact

@[expose] public section

noncomputable section
namespace Typical
open Filter Topology Finset

def agree (A B : Bits) (n : ℕ) := ∀ i < n, A i = B i

lemma same_bound {A B : Bits} {n : ℕ} {f : ℕ → ℝ} (hf : Weights f) (h : agree A B n) :
    |mass f B - mass f A| ≤ tail f n := by
  have a := hf.bounds A n
  have b := hf.bounds B n
  rw [pre_eq (f:=f) h] at a
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma apart_bound {A B : Bits} {n p : ℕ} {t : ℝ} (ht : t ∈ shifts)
    (hp : 0 < p) (h : ¬agree A B n) :
    t / 2 * (u n ^ p)^2 ≤ |moment p B t - moment p A t| := by
  classical
  have ex : ∃ i, A i ≠ B i := by
    by_contra! he
    exact h fun i _ => he i
  let i := Nat.find ex
  have e : ∀ j < i, A j = B j := fun j hj => not_not.mp (Nat.find_min ex hj)
  have ne : A i ≠ B i := Nat.find_spec ex
  have hi : i < n := lt_of_not_ge fun a => h fun j hj => e j (hj.trans_le a)
  have a : t ∈ Set.Ico (0:ℝ) 2 := ⟨ht.1.le,ht.2⟩
  have k := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (pow_nonneg (up n).le p)
    (pow_le_pow_left₀ (up _).le (anti (show i+1 ≤ n from hi)) p) 2) (half_pos ht.1).le
  apply (k.trans (gapP a hp i)).trans
  cases hA : A i <;> cases hB : B i
  · exact False.elim (ne (hA.trans hB.symm))
  · exact ((wtP a hp).separation e hA hB).trans (le_abs_self _)
  · rw [abs_sub_comm]
    exact ((wtP a hp).separation (fun j hj => (e j hj).symm) hB hA).trans (le_abs_self _)
  · exact False.elim (ne (hA.trans hB.symm))

def clusters (S : Set ℝ) (p : ℕ) :=
  ∃ M D : ℝ, 0 < M ∧ 0 < D ∧ ∀ n : ℕ, ∀ x ∈ S, ∃ T ⊆ S, x ∈ T ∧
    (∀ y ∈ T, |x-y| ≤ M * u n ^ p) ∧
    ∀ z ∈ T, ∀ y ∈ S, y ∉ T → D * (u n ^ p)^2 ≤ |z-y|

lemma cluster_bound (g : ℝ → ℝ) (j : ℕ) {a b c C : ℚ}
    (ha : 0 < a) (hb : b < 2) (hc : 0 < c) (hC : 0 < C) :
    clusters (group g (j,a,b,c,C)) (j+1) := by
  let p := j+1
  let S := group g (j,a,b,c,C)
  have ht (x : ℝ) (hx : x ∈ S) : x ∈ shifts :=
    ⟨lt_of_lt_of_le (by exact_mod_cast ha : (0:ℝ) < a) hx.2.2.2.2.1.1,
      lt_of_le_of_lt hx.2.2.2.2.1.2 (by exact_mod_cast hb : (b:ℝ) < 2)⟩
  choose! A he hk using fun x (hx : x ∈ S) => hx.2.2.2.2.2
  have eq (x : ℝ) (hx : x ∈ S) (y : ℝ) (hy : y ∈ S) :
      |moment p (A y) y - moment p (A x) y| ∈ Set.Icc (c * |x-y|) (C * |x-y|) := by
    have k := hk x hx y hy.2.2.2.2.1
    have e := he y hy
    unfold crossing at e k
    rw [sub_eq_zero.mp e,abs_sub_comm (normalized g j y)]
    exact k
  have a0 : (0:ℝ) < a := by exact_mod_cast ha
  have b2 : (b:ℝ) < 2 := by exact_mod_cast hb
  have c0 : (0:ℝ) < c := by exact_mod_cast hc
  have C0 : (0:ℝ) < C := by exact_mod_cast hC
  have h1 : 1 < (2:ℝ)^p := one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero j)
  have k := sub_pos.mpr h1
  have l := sub_pos.mpr b2
  refine ⟨((2/(2-b:ℝ))^p / (2^p-1))/c, (a:ℝ)/2/C,by positivity,by positivity,?_⟩
  intro n x hx
  let T := {y ∈ S | agree (A x) (A y) n}
  refine ⟨T,fun _ h => h.1,⟨hx,fun _ _ => rfl⟩,?_,?_⟩
  · rintro y ⟨hy,he⟩
    have h := ht y hy
    have hw := wtP (s:=y) ⟨h.1.le,h.2⟩ (Nat.succ_pos j)
    have z := (eq x hx y hy).1.trans ((same_bound hw he).trans
      (tailP ⟨h.1.le,hy.2.2.2.2.1.2⟩ b2 (Nat.succ_pos j) n))
    rw [div_mul_eq_mul_div,le_div_iff₀ c0]
    rw [mul_comm |x-y|,div_mul_eq_mul_div,mul_div_assoc]
    exact z
  · rintro z ⟨hz,hn⟩ y hy hn'
    have ne : ¬agree (A z) (A y) n := fun h => hn' ⟨hy,fun i hi =>
      (hn i hi).trans (h i hi)⟩
    have k := (apart_bound (ht y hy) (Nat.succ_pos j) ne).trans (eq z hz y hy).2
    rw [div_mul_eq_mul_div,div_le_iff₀ C0]
    rw [mul_comm |z-y|]
    exact le_trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
      hy.2.2.2.2.1.1 (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg _)) k

end Typical
