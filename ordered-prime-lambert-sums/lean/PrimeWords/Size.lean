module

public import PrimeWords.Sparse

@[expose] public section
noncomputable section
namespace PrimeWords
open Finset


theorem count_supported (B S : Finset ℕ) (R : ℕ)
    (h : ∀ e ∈ S, e ≠ 0 ∧ e.primeFactors ⊆ B ∧ e.primeFactorsList.length ≤ R) :
    #S ≤ (#B+1)^R := by
  let T := insert 1 B
  let v (x : Fin R → ↥T) := ∏ i, (x i : ℕ)
  have sub : S ⊆ univ.image v := by
    intro e he
    obtain ⟨hn,hp,hR⟩ := h e he
    let a := e.primeFactorsList ++ List.replicate (R - e.primeFactorsList.length) 1
    have hl : a.length = R := by simp [a,Nat.add_sub_of_le hR]
    have hm : ∀ p ∈ a, p ∈ T := by
      intro p hmem
      apply mem_insert.mpr
      rcases List.mem_append.mp hmem with h'|h'
      · obtain ⟨pr,hd⟩ := (Nat.mem_primeFactorsList hn).mp h'
        exact Or.inr (hp (Nat.mem_primeFactors.mpr ⟨pr,hd,hn⟩))
      · exact Or.inl (List.mem_replicate.mp h').2
    have pp : a.prod = e := by simp [a,Nat.prod_primeFactorsList hn]
    suffices ∀ n, a.length = n → ∃ x : Fin n → ↥T, (∏ i, (x i : ℕ)) = e by
      obtain ⟨x,hx⟩ := this R hl
      exact mem_image.mpr ⟨x,mem_univ _,hx⟩
    rintro _ rfl
    refine ⟨fun i => ⟨a.get i,hm _ (List.get_mem a i)⟩,?_⟩
    change (∏ i, a.get i) = e
    rwa [← List.prod_ofFn,List.ofFn_get]
  refine (card_le_card sub).trans (card_image_le.trans ?_)
  simpa [Fintype.card_fun] using Nat.pow_le_pow_left (card_insert_le 1 B) R

theorem contribution_bound {f : ℕ → ℤ} {R C : ℕ} (y : ℕ) (B : Finset ℕ)
    (h : ∀ e ∈ y.divisors, f e ≠ 0 →
      e.primeFactors ⊆ B ∧ e.primeFactorsList.length ≤ R ∧ |f e| ≤ C) :
    |contribution f y| ≤ ((#B+1:ℕ)^R : ℕ) * (C:ℤ) := by
  let S := y.divisors.filter fun e => f e ≠ 0
  have cap := count_supported B S R fun e he => by
    obtain ⟨hd,hne⟩ := mem_filter.mp he
    have hh := h _ hd hne
    exact ⟨ne_zero_of_dvd_ne_zero (Nat.mem_divisors.mp hd).2
      (Nat.mem_divisors.mp hd).1,hh.1,hh.2.1⟩
  have hs : contribution f y = ∑ e ∈ S, f e := by
    symm
    exact sum_subset (filter_subset _ _) fun e he hn => by
      by_contra hne
      exact hn (mem_filter.mpr ⟨he,hne⟩)
  rw [hs]
  refine (abs_sum_le_sum_abs f S).trans ((sum_le_sum (g:=fun _ => (C:ℤ))
    fun e he => ?_).trans ?_)
  · obtain ⟨hd,hne⟩ := mem_filter.mp he
    exact (h e hd hne).2.2
  · rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast cap) (by positivity)

variable {f : ℕ → ℤ} {R C : ℕ}

theorem Sparse.size (h : Sparse f R C) (y : ℕ) :
    |contribution f y| ≤ ((#y.primeFactors+1:ℕ)^R : ℕ) * (C:ℤ) := by
  apply contribution_bound
  intro e he hne
  obtain ⟨hd,hn⟩ := Nat.mem_divisors.mp he
  exact ⟨Nat.primeFactors_mono hd hn,h.order e hne,h.weight e⟩

theorem Sparse.away_size (h : Sparse f R C) (y : ℕ) (S : Finset ℕ) :
    |contribution (away S f) y| ≤ ((#(y.primeFactors \ S)+1:ℕ)^R : ℕ) * (C:ℤ) := by
  apply contribution_bound
  intro e he hne
  obtain ⟨hd,hn⟩ := Nat.mem_divisors.mp he
  unfold away at *
  split at *
  · contradiction
  next ht =>
    simp only [ht, ↓reduceIte]
    exact ⟨fun p hp => mem_sdiff.mpr
      ⟨Nat.primeFactors_mono hd hn hp,fun hm => ht ⟨p,hp,hm⟩⟩,h.order e hne,h.weight e⟩

end PrimeWords
