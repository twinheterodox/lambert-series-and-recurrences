module
public import Carries.Cap

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory
open scoped Classical

/-- Approximation in probability by finite divisibility tables. -/
def Valued (T : Cut → ℤ) :=
  ∀ ε : ℝ, 0 < ε → ∃ D, 0 < D ∧ ∃ t, Val D t ∧ mistake t T < ε

/-- Each multiple can be matched modulo D with arbitrary accuracy in probability. -/
def NearPeriod (T : Cut → ℤ) (D a : ℕ) :=
  ∀ w : Cut, ∀ ε : ℝ, 0 < ε → ∃ z : Cut, Same D z (a*w) ∧ moved T z < ε

variable {a b D K : ℕ} {T : Cut → ℤ}

lemma NearPeriod.refl (T D) : NearPeriod T D D := by
  intro w ε hε
  refine ⟨0,?_,?_⟩
  · have hs := same_add_mul (dvd_refl D) 0 w
    rw [zero_add] at hs
    exact fun hd => (hs hd).symm
  have he : disagree (fun u => T (u+0)) T = ∅ := by ext u; simp [disagree]
  rwa [moved,mistake,he,measureReal_empty]

lemma NearPeriod.gcd (ha : NearPeriod T D a) (hb : NearPeriod T D b) :
    NearPeriod T D (a.gcd b) := by
  intro w ε hε
  obtain ⟨x,hx,h1⟩ := ha ((a.gcdA b:Cut)*w) (ε/2) (by positivity)
  obtain ⟨y,hy,h2⟩ := hb ((a.gcdB b:Cut)*w) (ε/2) (by positivity)
  refine ⟨x+y,?_,lt_of_le_of_lt (moved_tri T x y) (by linarith)⟩
  have he := congrArg (Int.cast : ℤ → Cut) (Nat.gcd_eq_gcd_ab a b)
  push_cast at he
  intro hd
  rw [he,add_mul,mul_assoc,mul_assoc (b:Cut),map_add,map_add,hx hd,hy hd]

lemma NearPeriod.mul (ha : NearPeriod T D a) (h : a ∣ b) :
    NearPeriod T D b := by
  obtain ⟨k,rfl⟩ := h
  intro w ε hε
  rw [Nat.cast_mul,mul_assoc]
  exact ha _ _ hε

theorem Stable.strip_period (hs : Stable T K) (ht : Valued T) (hd : 0 < D)
    {p} (hp : Nat.Prime p) : NearPeriod T D (strip K.factorial D p) := by
  intro w ε hε
  obtain ⟨E,he,t,hv,hm⟩ := ht (ε/130) (by positivity)
  have hx := gcd_strip (Nat.factorial_pos K) he hd p
  let J := strip K.factorial E p
  have hh : Hits (D.gcd J) ((strip K.factorial D p:Cut)*w) := by
    have hg := Nat.gcd_pos_of_pos_left J hd
    refine ⟨hg,?_⟩
    rw [map_mul,map_natCast,(ZMod.natCast_eq_zero_iff _ _).mpr hx,zero_mul]
  obtain ⟨v,hv'⟩ := mul_rep hd hh
  refine ⟨J*v,fun h => (hv' h).symm,?_⟩
  exact (hs.strip_bound he (hv.mul (dvd_mul_left E K.factorial)) hp v).trans_lt (by linarith)

theorem Stable.period (hs : Stable T K) (ht : Valued T) (hd : 0 < D) :
    NearPeriod T D K.factorial := by
  have hx : ∃ a : ℕ, 0 < a ∧ NearPeriod T D a := ⟨D,hd,NearPeriod.refl _ _⟩
  let r := Nat.find hx
  obtain ⟨hr,hp⟩ := Nat.find_spec hx
  change 0 < r at hr
  change NearPeriod T D r at hp
  apply hp.mul
  apply (Nat.factorization_le_iff_dvd hr.ne' (Nat.factorial_pos K).ne').mp
  intro p
  by_cases h : p.Prime
  · let b := strip K.factorial D p
    have h1 : r ≤ r.gcd b := Nat.find_min' hx
      ⟨Nat.gcd_pos_of_pos_left b hr,hp.gcd (hs.strip_period ht hd h)⟩
    have he := Nat.le_antisymm (Nat.gcd_le_left b hr) h1
    have h2 : r ∣ b := he ▸ Nat.gcd_dvd_right r b
    have hm := Nat.factorial_pos K
    have h3 := (Nat.factorization_le_iff_dvd hr.ne' (strip_pos hm hd p).ne').mpr h2 p
    rwa [strip_fact hm hd] at h3
  rw [Nat.factorization_eq_zero_of_not_prime _ h]
  exact Nat.zero_le _

end Carries
