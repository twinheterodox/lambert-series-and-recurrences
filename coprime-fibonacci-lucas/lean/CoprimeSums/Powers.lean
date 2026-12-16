module

public import CoprimeSums.Span

@[expose] public section
noncomputable section
namespace CoprimeSums
open Finset

open scoped Classical

def lambertValue (S : Set ℕ) (x : ℂ) := ∑' n : ℕ, if n ∈ S then (x^n-1)⁻¹ else 0

variable {F : Type} [Field F] {σ : F →+* ℂ} {α : F} {S : Set ℕ}

def pulse (d : ℕ) (_n i : ℕ) : F := if d ∣ i then 1 else 0

theorem power_eq (h : Base σ α) {d : ℕ} (hd : 0 < d) :
    lambert σ α S d (pulse d) = fun n => if n ∈ S then ((σ α ^ d)^n-1)⁻¹ else 0 := by
  funext n
  by_cases hn : n ∈ S
  · simp only [lambert,ite_eq_left hn,block]
    rw [sum_eq_single_of_mem d (mem_Icc.mpr ⟨hd,le_rfl⟩)]
    · have ha := pow_ne_zero (n*d) ((map_ne_zero σ).mpr h.ne)
      simp only [pulse,Nat.mod_self,dvd_zero,ite_eq_left,one_mul,map_div₀,map_sub,map_one,
        map_pow,map_inv₀,←pow_mul,mul_comm d n,inv_pow]
      rw [show 1-((σ α)^(n*d))⁻¹ = ((σ α)^(n*d)-1)/((σ α)^(n*d)) by field_simp,
        div_div_eq_mul_div,inv_mul_cancel₀ ha,one_div]
    · intro i hi hne
      have hnd : ¬ d ∣ i%d := by
        rw [Nat.dvd_mod_iff (dvd_refl d)]
        exact fun hh => hne (le_antisymm (mem_Icc.mp hi).2 (Nat.le_of_dvd (mem_Icc.mp hi).1 hh))
      simp [pulse,hnd]
  · simp [lambert,hn]

theorem power_series (h : Base σ α) (hp : ∀ n ∈ S, 0 < n) {d : ℕ} (hd : 0 < d) :
    Summable (fun n : ℕ => if n ∈ S then ((σ α ^ d)^n-1)⁻¹ else 0) ∧
      HasSum (pieces σ α S (pulse d)) (lambertValue S (σ α^d)) := by
  have hh := Table.change_order h hd (c := pulse d) Set.finite_range_const hp
  rw [power_eq h hd] at hh
  refine ⟨hh.1,hh.2.congr_fun fun k => ?_⟩
  simp only [pieces,pulse,Nat.dvd_mod_iff (dvd_refl d)]

theorem powers_independent [NumberField F] (h : Base σ α) (hp : ∀ n ∈ S, 0 < n)
    (hs : S.Pairwise Nat.Coprime) (hi : S.Infinite) (D : Finset ℕ) (hd : ∀ d ∈ D, 0 < d)
    (r : F) (a : ℕ → F) (he : σ r + ∑ d ∈ D, σ (a d)*lambertValue S (σ α^d) = 0) :
    r = 0 ∧ ∀ d ∈ D, a d = 0 := by
  refine independent_of_test D (fun d => lambertValue S (σ α^d)) r a ?_ he
  intro hn hv
  let t := D.filter fun d => a d ≠ 0
  have ht : t.Nonempty := by obtain ⟨d,hd',ha⟩ := hn; exact ⟨d,mem_filter.mpr ⟨hd',ha⟩⟩
  let m := t.min' ht
  obtain ⟨hm,hne⟩ := mem_filter.mp (show m ∈ t from min'_mem t ht)
  let q := (D.sup id).factorial
  have hq : 0 < q := Nat.factorial_pos _
  have hf (d : ℕ) (hd' : d ∈ D) : d ∣ q := Nat.dvd_factorial (hd d hd') (le_sup (f := id) hd')
  let c (_n i : ℕ) := ∑ d ∈ D, a d * pulse d 0 i
  refine linear_test h hq hp hs hi D pulse a (fun d => lambertValue S (σ α^d))
    (fun d hD => (power_series h hp (hd d hD)).2) c Set.finite_range_const ?_ ?_ hv
  · intro n _ i
    exact sum_congr rfl fun d hd' => by simp only [pulse,Nat.dvd_mod_iff (hf d hd')]
  intro n _
  refine ⟨m%q,Nat.mod_lt _ hq,?_⟩
  unfold c
  rw [sum_eq_single_of_mem m hm]
  · simpa [pulse,Nat.dvd_mod_iff (hf m hm)] using hne
  · intro d hd' hdm
    by_cases ha : a d = 0
    · rw [ha,zero_mul]
    have hh : m ≤ d := min'_le _ d (mem_filter.mpr ⟨hd',ha⟩)
    have hz : ¬d ∣ m%q := by
      rw [Nat.dvd_mod_iff (hf d hd')]
      exact fun hdv => hdm (le_antisymm (Nat.le_of_dvd (hd m hm) hdv) hh)
    simp [pulse,hz]
end CoprimeSums
