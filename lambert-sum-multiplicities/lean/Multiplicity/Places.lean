module
public import Multiplicity.Delta
public import Multiplicity.Table

@[expose] public section
namespace Multiplicity.Lower
open LargeBases Finset Primes
noncomputable section

variable {f : ℕ → ℕ} {a b s t m L V n : ℕ} {z K : ℝ}

def Shift (a n t : ℕ) (z K : ℝ) : Prop :=
  Light K (n+1) ∧ ∃ v, Cof z t v ∧ a*v = n+1

theorem regular (hd : Data f b b) (hl : 0 < L) (ha : a ∣ L)
    (hf : ∀ c, c ∣ L → ∀ w, Cof z t w → 1 < w → f (c*w) ≤ m)
    (hs : Shift a n t z K) :
    (F f a:ℝ) ≤ b*tail f b n ∧
    (b:ℝ)*tail f b n ≤ F f a + (↑(L*2^t*m:ℕ):ℝ) + K := by
  obtain ⟨he,v,hv,h⟩ := hs
  obtain ⟨h₀,h₁⟩ := read_light hd.base hd.bound he
  have hr := hd.step n
  have hp := deposit (f:=f) (Nat.pos_of_dvd_of_pos ha hl) hv.pos
  rw [h] at hp
  rw [← hp,Nat.cast_add] at hr
  have hb := Nat.cast_le (α:=ℝ) |>.mpr (extra_bound hl ha hv hf)
  constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) (fresh f a v)]

theorem high (hd : Data f b b) (hl : 0 < L) (hv : Cof z (s*t) V)
    (hp : s*m ≤ fresh f L V) (hs : Shift (L*V) n t z K) :
    (F f L:ℝ) + (↑(s*m:ℕ):ℝ) ≤ b*tail f b n ∧
    (b:ℝ)*tail f b n ≤ F f L + (↑(L*2^(s*t+t)*b:ℕ):ℝ) + K := by
  obtain ⟨he,v,hu,h⟩ := hs
  obtain ⟨h₀,h₁⟩ := read_light hd.base hd.bound he
  have hr := hd.step n
  have ha := deposit (f:=f) hl (hv.mul hu).pos
  rw [← mul_assoc,h] at ha
  rw [← ha,Nat.cast_add] at hr
  have hb := Nat.cast_le (α:=ℝ) |>.mpr (extra_bound hl (dvd_refl L) (hv.mul hu)
    (fun _ _ _ _ _ => hd.bound _))
  have hg := Nat.cast_le (α:=ℝ) |>.mpr (hp.trans (fresh_mono hl hv.pos hu.pos))
  constructor <;> linarith

variable {h p W r : ℕ}

theorem place (hh : Hit W r h p z K) (ht : quota ≤ t) {i : Row} (hi : i ∈ rows h) :
    Shift (fixed W r i 1) (poly i p) t z K := by
  obtain ⟨hl,v,hv,he⟩ := hh.2.2 i hi
  exact ⟨hl,v,hv.weaken le_rfl ht,he⟩

theorem compare (hd : Data f b b) (hl : 0 < L) (he : 2 ∣ L)
    (hf : ∀ c, c ∣ L → ∀ w, Cof z t w → 1 < w → f (c*w) ≤ m)
    (hv : Cof z (s*t) V) (hp : s*m ≤ fresh f L V)
    (ht : quota ≤ t) (hh : Hit W r h p z K) (ha : Table W r h L V) :
    (↑(s*m:ℕ):ℝ) - 2*↑(L*2^t*m:ℕ) - 2*K ≤ b*delta f b h p ∧
    (b:ℝ)*delta f b h p ≤ ↑(L*2^(s*t+t)*b:ℕ) + (↑(L*2^t*m:ℕ):ℝ) + 2*K := by
  have h₁ := place hh ht (i:=(1,false)) (by simp [rows])
  have h₂ := place hh ht (i:=(1,true)) (by simp [rows])
  have h₃ := place hh ht (i:=(h,false)) (by simp [rows])
  have h₄ := place hh ht (i:=(h,true)) (by simp [rows])
  rw [ha.a] at h₁
  rw [ha.b] at h₂
  rw [ha.c] at h₃
  rw [ha.m] at h₄
  simp only [poly,one_mul,Bool.false_eq_true,↓reduceIte] at h₁ h₂ h₃ h₄
  obtain ⟨hl₁,hu₁⟩ := regular hd hl he hf h₁
  obtain ⟨hl₂,hu₂⟩ := regular hd hl he hf h₂
  obtain ⟨hl₃,hu₃⟩ := regular hd hl (dvd_refl L) hf h₃
  obtain ⟨hl₄,hu₄⟩ := high hd hl hv hp h₄
  unfold delta
  constructor <;> linarith

end
end Multiplicity.Lower
