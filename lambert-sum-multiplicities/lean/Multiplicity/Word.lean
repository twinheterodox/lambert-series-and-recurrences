module
public import LargeBases.Series
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

@[expose] public section
namespace Multiplicity
open Finset ArithmeticFunction
noncomputable section

def Z (u : ℕ → ℤ) (n : ℕ) := ∑ d ∈ n.divisors, u d
def inverse (H : ℕ → ℤ) (n : ℕ) := ∑ d ∈ n.divisors, moebius (n/d) * H d
def V (m : ℕ) (u : ℕ → ℤ) := inverse (fun d => if m < d then Z u (d+1) else 0)

def Rule (m : ℕ) (u : ℕ → ℤ) : Prop :=
  (∀ i ≤ m, u i = 0) ∧ u (m+1) = 1 ∧
    ∀ n > m, 0 < Z u n ∧ u n = if 0 < V m u n then 1 else 0

def Segment (m N : ℕ) (u : ℕ → ℤ) : Prop :=
  (∀ i ≤ m, u i = 0) ∧ u (m+1) = 1 ∧
    ∀ n > m, n ≤ N → 0 < Z u n ∧ u n = if 0 < V m u n then 1 else 0

variable {m n p N : ℕ} {u v H : ℕ → ℤ}

theorem invert : (∀ n > 0, Z u n = H n) ↔ ∀ n > 0, inverse H n = u n := by
  have he := sum_eq_iff_sum_mul_moebius_eq (f:=u) (g:=H)
  simp only [Nat.sum_divisorsAntidiagonal' (fun i j => (moebius i : ℤ)*H j),Int.cast_id] at he
  exact he

theorem Z_inv (hn : 0 < n) : Z (inverse H) n = H n :=
  invert.mpr (fun _ _ => rfl) n hn

theorem low (hd : p ∈ n.properDivisors) : 2*p ≤ n := by
  obtain ⟨⟨q,hq⟩,hl⟩ := Nat.mem_properDivisors.mp hd
  have hq' : 2 ≤ q := by
    by_contra! h
    interval_cases q <;> simp_all
  rw [hq,mul_comm]
  gcongr

theorem Z_eq (h : ∀ i ≤ n, u i = v i) : Z u n = Z v n := by
  exact sum_congr rfl fun d hd =>
    h d (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.mem_divisors.mp hd).1)

theorem V_eq (h : ∀ i ≤ n+1, u i = v i) : V m u n = V m v n := by
  simp only [V,inverse]
  apply sum_congr rfl
  intro d hd
  have hl := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hd).2) (Nat.mem_divisors.mp hd).1
  rw [Z_eq (u:=u) (v:=v) (n:=d+1) (fun i hi => h i (by omega))]

theorem next_eq (hn : 0 < n) (h : ∀ i, 2*i ≤ n+2 → u i = v i)
    (he : u (n+1) = v (n+1)) : V m u n = V m v n := by
  have hz : Z u (n+1) = Z v (n+1) := by
    unfold Z
    rw [← Nat.insert_self_properDivisors (Nat.succ_ne_zero n),
      sum_insert Nat.self_notMem_properDivisors,sum_insert Nat.self_notMem_properDivisors,he]
    exact congrArg (_ + ·) (sum_congr rfl fun i hi => h i (by have := low hi; omega))
  simp only [V,inverse]
  rw [← Nat.insert_self_properDivisors hn.ne',sum_insert Nat.self_notMem_properDivisors,
    sum_insert Nat.self_notMem_properDivisors,hz]
  apply congrArg (fun z : ℤ => (moebius (n/n) * (if m < n then Z v (n+1) else 0)) + z)
  apply sum_congr rfl
  intro d hd
  have := low hd
  rw [Z_eq (u:=u) (v:=v) (n:=d+1) (fun i hi => h i (by omega))]

theorem Segment.at_prime (hu : Segment m N u) (hm : 1 ≤ m) (hp : p.Prime) (hmp : m < p)
    (hpN : p ≤ N) : u p = 1 := by
  obtain ⟨h,e⟩ := hu.2.2 p hmp hpN
  simp [Z,hp.divisors,hp.ne_one.symm,hu.1 1 hm] at h
  split at e <;> omega

theorem agree (hm : 1 ≤ m) (hu : Segment m N u) (hv : Segment m N v)
    (hn : 2*n ≤ N) : u n = v n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases le_or_gt n m with h | h
    · rw [hu.1 n h,hv.1 n h]
    by_cases h' : n = m+1
    · rw [h',hu.2.1,hv.2.1]
    obtain ⟨p,hp,h₁,h₂⟩ := Nat.exists_prime_lt_and_le_two_mul (n-1) (by omega)
    have he : u p = v p := (hu.at_prime hm hp (by omega) (by omega)).trans
      (hv.at_prime hm hp (by omega) (by omega)).symm
    have f (i : ℕ) (hi : n ≤ i) (hi' : i < p) (hnext : u (i+1) = v (i+1)) : u i = v i := by
      have hV : V m u i = V m v i :=
        next_eq (by omega) (fun j hj => ih j (by omega) (by omega)) hnext
      rw [(hu.2.2 i (by omega) (by omega)).2,(hv.2.2 i (by omega) (by omega)).2,hV]
    have hall : ∀ j ≤ p-n, u (p-j) = v (p-j) := by
      intro j
      induction j with
      | zero => exact fun _ => he
      | succ j ih =>
        intro hj
        apply f _ (by omega) (by omega)
        rw [show p-(j+1)+1 = p-j by omega]
        exact ih (by omega)
    simpa [show p-(p-n) = n by omega] using hall (p-n) le_rfl

theorem Rule.seg (hu : Rule m u) (N : ℕ) : Segment m N u :=
  ⟨hu.1,hu.2.1,fun n hn _ => hu.2.2 n hn⟩

theorem glue (hm : 1 ≤ m) (hs : ∀ N, ∃ u, Segment m N u) : ∃! u, Rule m u := by
  choose U hU using hs
  let w := fun i => U (2*i) i
  have he (N i : ℕ) (hi : i ≤ N) : w i = U (2*N) i :=
    agree (u:=U (2*i)) hm (hU (2*i)) ⟨(hU (2*N)).1,(hU (2*N)).2.1,
      fun n hn hn' => (hU (2*N)).2.2 n hn (by omega)⟩ le_rfl
  have hw : Rule m w := by
    refine ⟨fun i hi => (hU (2*i)).1 i hi,(hU (2*(m+1))).2.1,?_⟩
    intro n hn
    rw [Z_eq (u:=w) (v:=U (2*(n+1))) (fun i hi => he (n+1) i (by omega)),
      V_eq (m:=m) (n:=n) (he (n+1)),he (n+1) n (by omega)]
    exact (hU (2*(n+1))).2.2 n hn (by omega)
  exact ⟨w,hw,fun v hv => funext fun n => agree hm (hv.seg (2*n)) (hw.seg _) le_rfl⟩

end
end Multiplicity
