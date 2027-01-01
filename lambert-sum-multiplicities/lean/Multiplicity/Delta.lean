module
public import Multiplicity.Packing

@[expose] public section
namespace Multiplicity.Lower
open LargeBases Finset
noncomputable section

variable {f : ℕ → ℕ} {b p h N D : ℕ}

def Period (f : ℕ → ℕ) (b N D : ℕ) : Prop :=
  ∀ i j, N ≤ i → N ≤ j → i ≡ j [MOD D] → ∃ z : ℤ, tail f b i - tail f b j = z

def delta (f : ℕ → ℕ) (b h p : ℕ) :=
  tail f b (h*p^2) - tail f b (h*p) - (tail f b (p^2) - tail f b p)

theorem increments (hh : h.Prime) (hp : p.Prime) (hl : h < p) :
    F f (h*p^2) = f (p^2) + f (h*p^2) + F f (h*p) ∧ F f (p^2) = f (p^2) + F f p := by
  have hd := dvd_pow_self p (by decide : 2 ≠ 0)
  have hpp := hp.pos
  have hhh := hh.pos
  have hs : p^2 ∉ (h*p).divisors := by
    intro he
    have hv := Nat.dvd_of_mem_divisors he
    rw [sq] at hv
    exact hl.not_ge (Nat.le_of_dvd hhh (Nat.dvd_of_mul_dvd_mul_right hpp hv))
  have hp' : p < p^2 := by rw [sq]; exact lt_mul_of_one_lt_left hpp hp.one_lt
  have hq := Nat.mul_lt_mul_of_pos_left hp' hhh
  have ha : (h*p^2).divisors \ (h*p).divisors = {p^2,h*p^2} := by
    ext x
    rw [mem_sdiff,mem_insert,mem_singleton]
    constructor
    · rintro ⟨hx,hx'⟩
      obtain ⟨a,c,h₁,h₂,rfl⟩ := Nat.dvd_mul.mp (Nat.dvd_of_mem_divisors hx)
      obtain ⟨k,hk,rfl⟩ := (Nat.dvd_prime_pow hp).mp h₂
      have he : k = 2 := by
        by_contra hn
        have hk' : p^k ∣ p := by simpa using pow_dvd_pow p (show k ≤ 1 by omega)
        exact hx' (Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul h₁ hk',by positivity⟩)
      rw [he]
      rcases (Nat.dvd_prime hh).mp h₁ with rfl|rfl <;> simp
    rintro (rfl|rfl)
    · exact ⟨Nat.mem_divisors.mpr ⟨dvd_mul_left _ _,by positivity⟩,hs⟩
    exact ⟨Nat.mem_divisors.mpr ⟨dvd_refl _,by positivity⟩,fun he =>
      hq.not_ge (Nat.le_of_dvd (by positivity) (Nat.dvd_of_mem_divisors he))⟩
  have hb : (p^2).divisors \ p.divisors = {p^2} := by
    ext x
    rw [mem_sdiff,mem_singleton]
    constructor
    · rintro ⟨hx,hx'⟩
      obtain ⟨k,hk,rfl⟩ := (Nat.mem_divisors_prime_pow hp 2).mp hx
      have hne : ¬ k ≤ 1 := fun h => hx' (Nat.mem_divisors.mpr
        ⟨by simpa using pow_dvd_pow p h,hp.ne_zero⟩)
      rw [show k = 2 by omega]
    rintro rfl
    exact ⟨Nat.mem_divisors.mpr ⟨dvd_refl _,by positivity⟩,fun he =>
      hp'.not_ge (Nat.le_of_dvd hpp (Nat.dvd_of_mem_divisors he))⟩
  have hne : p^2 ≠ h*p^2 := (lt_mul_of_one_lt_left (by positivity) hh.one_lt).ne
  have h₁ := F_sub (f:=f) (Nat.mul_dvd_mul_left h hd) (by positivity)
  have h₂ := F_sub (f:=f) hd (by positivity)
  rw [ha,sum_pair hne] at h₁
  rw [hb,sum_singleton] at h₂
  exact ⟨h₁.symm,h₂.symm⟩

theorem residue (hd : Data f b b) (ht : Period f b N D) (hh : h.Prime) (hp : p.Prime)
    (hl : h < p) (hn : N < p) (he : p ≡ 1 [MOD D]) :
    ∃ z : ℤ, (f (h*p^2):ℝ) + delta f b h p = b*(z:ℝ) := by
  have hsq : p ≤ p^2 := by rw [sq]; exact le_mul_of_one_le_left (Nat.zero_le _) hp.one_lt.le
  have hpp : p^2 ≡ p [MOD D] := (show p^2 ≡ 1 [MOD D] by simpa using he.pow 2).trans he.symm
  have aux (a c : ℕ) (ha : N < a) (hc : N < c) (hm : a ≡ c [MOD D]) :
      ∃ z : ℤ, (F f a:ℝ) - F f c + (tail f b a - tail f b c) = b*(z:ℝ) := by
    obtain ⟨z,hz⟩ := ht (a-1) (c-1) (by omega) (by omega) (hm.sub_right (by omega) (by omega))
    have h₁ := hd.step (a-1)
    have h₂ := hd.step (c-1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ a)] at h₁
    rw [Nat.sub_add_cancel (by omega : 1 ≤ c)] at h₂
    exact ⟨z,by rw [← hz]; linarith⟩
  have hhp := le_mul_of_one_le_left (Nat.zero_le p) hh.one_lt.le
  obtain ⟨w,hw⟩ := aux _ _ (hn.trans_le hsq) hn hpp
  obtain ⟨z,hz⟩ := aux _ _ (hn.trans_le (hhp.trans (Nat.mul_le_mul_left h hsq))) (hn.trans_le hhp)
    (hpp.mul_left h)
  obtain ⟨h₁,h₂⟩ := increments (f:=f) hh hp hl
  rw [h₁] at hz
  rw [h₂] at hw
  refine ⟨z-w,?_⟩
  unfold delta
  push_cast at *
  linarith

end
end Multiplicity.Lower
