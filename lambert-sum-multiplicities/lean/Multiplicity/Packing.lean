module
public import LargeBases.Parameters

@[expose] public section
namespace Multiplicity.Lower
open LargeBases E257 E257.Sieve Finset
noncomputable section

variable {f : ℕ → ℕ} {b L t m s a u v c : ℕ} {z : ℝ}

def Recurs (f : ℕ → ℕ) (L t m : ℕ) (z : ℝ) : Prop :=
  ∃ c, c ∣ L ∧ ∃ w, Cof z t w ∧ 1 < w ∧ m ≤ f (c*w)

theorem layers (R : ℕ) : ∃ L t, 0 < L ∧ 2 ∣ L ∧ R ≤ t ∧ ∀ f b, Data f b b →
    ∃ m, 0 < m ∧ (∀ z, Recurs f L t m z) ∧
      ∃ z, ∀ c, c ∣ L → ∀ w, Cof z t w → 1 < w → f (c*w) ≤ m := by
  obtain ⟨A,n,_,hn,h⟩ := necessary
  let L := 2*Nat.factorial A
  let t := R + count n
  refine ⟨L,t,Nat.mul_pos (by decide) (Nat.factorial_pos _),dvd_mul_right _ _,by unfold t; omega,?_⟩
  intro f b hd
  obtain ⟨a,ha,ho⟩ := (h f b hd).occurs hn
  obtain ⟨ha₀,ha₁⟩ := mem_Icc.mp ha
  have he (z : ℝ) : Recurs f L t 1 z := by
    obtain ⟨w,hw,hw',hf⟩ := ho z
    exact ⟨a,dvd_mul_of_dvd_right (Nat.dvd_factorial ha₀ ha₁) _,w,
      hw.weaken le_rfl (Nat.le_add_left _ _),hw',hf⟩
  have h₀ (z : ℝ) : Recurs f L t 0 z := by
    obtain ⟨c,hc,w,hw,hw',_⟩ := he z
    exact ⟨c,hc,w,hw,hw',Nat.zero_le _⟩
  obtain ⟨m,_,hm,z,hz⟩ := peak (fun z m => Recurs f L t m z) h₀
    (fun _ _ _ hle ⟨c,hc,w,hw,hw',hf⟩ => ⟨c,hc,w,hw.weaken hle le_rfl,hw',hf⟩)
    (B:=b) ⟨0,fun _ ⟨c,_,w,_,_,hf⟩ => hf.trans (hd.bound _)⟩
  exact ⟨m,hz 1 (he z),hm,z,fun c hc w hw hw' => hz _ ⟨c,hc,w,hw,hw',le_rfl⟩⟩

theorem insert_digit (hl : 0 < L) (hc : c ∣ L) (hu : 0 < u) (hv : L*u < v) :
    fresh f L u + f (c*v) ≤ fresh f L (u*v) := by
  have hv₀ : 0 < v := by omega
  have hd : c*v ∈ ((L*u)*v).divisors \ (L*u).divisors := by
    refine mem_sdiff.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul
      (dvd_mul_of_dvd_left hc _) (dvd_refl _),by positivity⟩,fun hd => ?_⟩
    exact hv.not_ge (Nat.le_of_dvd (by positivity)
      ((dvd_mul_left _ _).trans (Nat.mem_divisors.mp hd).1))
  have hh : f (c*v) ≤ ∑ d ∈ ((L*u)*v).divisors \ (L*u).divisors, f d :=
    single_le_sum (fun _ _ => Nat.zero_le _) hd
  have ha := deposit (f:=f) hl hu
  have hb := deposit (f:=f) hl (show 0 < u*v by positivity)
  rw [← Nat.mul_assoc,← F_sub (dvd_mul_right (L*u) v) (by positivity)] at hb
  omega

theorem pack (hl : 0 < L) (ho : ∀ z, Recurs f L t m z) (s : ℕ) (z : ℝ) :
    ∃ v, Cof z (s*t) v ∧ s*m ≤ fresh f L v := by
  induction s with
  | zero => exact ⟨1,Cof.one,by simp⟩
  | succ s ih =>
    obtain ⟨v,hv,hf⟩ := ih
    obtain ⟨c,hc,w,hw,h1,hw'⟩ := ho (max z (↑(L*v:ℕ)))
    have hvw : L*v < w := Nat.cast_lt.mp ((le_max_right _ _).trans_lt (hw.large h1))
    rw [Nat.succ_mul,Nat.succ_mul]
    exact ⟨v*w,hv.mul (hw.weaken (le_max_left _ _) le_rfl),
      (Nat.add_le_add hf hw').trans (insert_digit hl hc hv.pos hvw)⟩

theorem extra_bound (hl : 0 < L) (ha : a ∣ L) (hu : Cof z t u)
    (hf : ∀ c, c ∣ L → ∀ w, Cof z t w → 1 < w → f (c*w) ≤ m) :
    fresh f a u ≤ L * 2^t * m := by
  have hp := Nat.pos_of_dvd_of_pos ha hl
  let S := (a*u).divisors \ a.divisors
  have hs : S ⊆ (a.divisors ×ˢ u.divisors).image (fun p => p.1*p.2) := by
    intro d hd
    obtain ⟨c,hc,w,hw,_,rfl⟩ := factors hd
    exact mem_image.mpr ⟨(c,w),mem_product.mpr ⟨hc,hw⟩,rfl⟩
  have hh := (card_le_card hs).trans card_image_le
  rw [card_product] at hh
  have hc : a.divisors.card ≤ a := Nat.cast_le (α:=ℝ) |>.mp (tau_le_self a)
  rw [fresh_eq hp hu.pos]
  refine le_trans (b:=∑ _d ∈ S, m) (sum_le_sum ?_) ?_
  · intro d hd
    obtain ⟨c,hc,w,hw,h1,rfl⟩ := factors hd
    exact hf c ((Nat.dvd_of_mem_divisors hc).trans ha) w (hu.of_dvd (Nat.dvd_of_mem_divisors hw)) h1
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (hh.trans (Nat.mul_le_mul (hc.trans (Nat.le_of_dvd hl ha)) hu.card))

end
end Multiplicity.Lower
