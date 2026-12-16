module

public import PrimeWords.Slice

@[expose] public section
noncomputable section
namespace PrimeWords
open Finset

namespace ArrayData
open Screen

variable {s K H : ℕ} (A : ArrayData s K H)

variable {α : Type} {χ : ℕ → Option α} {F S : Finset ℕ} {B Y : ℕ}

theorem sandwich (χ : ℕ → Option α) (F S : Finset ℕ) (B Y : ℕ)
    (side : ∀ p ∈ F \ S, p ≤ B ∨ Y < p)
    (mid : ∀ p ∈ S, B < p ∧ p ≤ Y) :
    word χ F = word χ ((F \ S).filter (· ≤ B)) ++ word χ (F ∩ S) ++
      word χ ((F \ S).filter (B < ·)) := by
  let X := (F \ S).filter (· ≤ B)
  let Z := (F \ S).filter (B < ·)
  have hx : Before X (F ∩ S) := fun _ h _ g =>
    (mem_filter.mp h).2.trans_lt (mid _ (mem_inter.mp g).2).1
  have hz : Before (X ∪ (F ∩ S)) Z := by
    intro p h q g
    obtain ⟨ha,hb⟩ := mem_filter.mp g
    rcases mem_union.mp h with h|h
    · exact (mem_filter.mp h).2.trans_lt hb
    exact (mid _ (mem_inter.mp h).2).2.trans_lt ((side _ ha).resolve_left hb.not_ge)
  have he : X ∪ F ∩ S ∪ Z = F := by
    ext p
    simp only [X,Z,mem_union,mem_filter,mem_inter,mem_sdiff]
    by_cases h : p ≤ B <;> by_cases g : p ∈ S <;> simp [h,g,lt_iff_not_ge]
  rw [← word_join χ hx,← word_join χ hz,he]

variable {A} {m : Fin s → ℕ} {d r P L k : ℕ}

theorem Trial.band (h : A.Trial d r P Y L m) (hp : A.Place P)
    (hy : A.floorPrime ≤ Y) (hk : 0 < k) (hu : k ≤ H) (i : Fin s) :
    ∀ p ∈ (m i+k).primeFactors \ A.stock, p ≤ 2*s*H ∨ A.floorPrime < p := by
  intro p hh
  obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hh
  by_cases g : p ∈ P.primeFactors
  · exact Or.inr (hp.2 p g)
  have hn := mt (A.base_iff hp d (Nat.mem_primeFactors.mp h₁).1).mp (not_or.mpr ⟨h₂,g⟩)
  exact (h.avoid k hk hu i p (mem_filter.mpr ⟨h₁,hn⟩)).imp_right (hy.trans_lt ·)

theorem Trial.order [DecidableEq α] (h : A.Trial d r P Y L m)
    (hp : A.Place P) (hy : A.floorPrime ≤ Y) (hb : 2*s*H ≤ A.D)
    {e : ℕ} (sy : Synchronized χ e K A.r.proj A.q A.f)
    (hk : 0 < k) (hu : k ≤ K) (i j : Fin s) (he : A.r.proj k i = A.r.proj k j) :
    Match e (word χ (m i+k).primeFactors) (word χ (m j+k).primeFactors) := by
  have eq : (m i+k).primeFactors \ A.stock = (m j+k).primeFactors \ A.stock := by
    ext p
    by_cases hs : p ∈ A.stock
    · simp [hs]
    by_cases hr : p.Prime
    · have hv := h.eq_dvd he (hr.coprime_iff_not_dvd.mpr (mt (A.root_iff hr).mp hs))
      simp [Nat.mem_primeFactors,hr,hv,hk.ne']
    simp [Nat.mem_primeFactors,hr]
  have hh := hu.trans A.range.le
  have mid (p) (hh : p ∈ A.stock) : 2*s*H < p ∧ p ≤ A.floorPrime :=
    ⟨hb.trans_lt (A.mem_stock hh).2,A.below _ hh⟩
  rw [sandwich χ _ _ _ _ (h.band hp hy hk hh i) mid,
    sandwich χ _ _ _ _ (h.band hp hy hk hh j) mid,eq,h.stock hk hh,h.stock hk hh]
  exact ((sy.2 k hk hu i j he).left _).right _


end ArrayData

end PrimeWords
