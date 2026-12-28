module
public import Carries.Definitions
public import Carries.Events

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open scoped Classical

def Val {α : Type*} (D : ℕ) (h : Cut → α) : Prop :=
  ∀ ⦃u v⦄, (∀ d, d ∣ D → (Hits d u ↔ Hits d v)) → h u = h v

variable {α : Type*} {D E : ℕ} {h : Cut → α}

lemma Val.cyl (hh : Val D h) (hd : 0 < D) : Cyl D h :=
  fun _ _ hs => hh fun d h => Iff.of_eq (hits_cyl d (hs.mono hd h))

lemma Val.mul (hh : Val D h) (he : D ∣ E) : Val E h :=
  fun _ _ hs => hh fun d h => hs d (h.trans he)

lemma hits_int {d : ℕ} (hd : 0 < d) (n : ℤ) : Hits d n ↔ (d:ℤ) ∣ n := by
  simp [Hits,hd,ZMod.intCast_zmod_eq_zero_iff_dvd]

lemma Val.gcd (hh : Val D h) (hd : 0 < D) (n : ℤ) :
    h n = h (Int.gcd D n) := by
  apply hh
  intro d h
  have hp := Nat.pos_of_dvd_of_pos h hd
  rw [hits_int hp,hits_nat hp]
  exact ⟨fun a => Int.dvd_gcd (by exact_mod_cast h) a,
    fun a => dvd_trans (by exact_mod_cast a : (d:ℤ) ∣ (Int.gcd D n : ℤ)) (Int.gcd_dvd_right _ _)⟩

def center (D : ℕ) (n : ℤ) : ℚ := n / (D:ℚ)

lemma center_den (hd : 0 < D) (n : ℤ) :
    (center D n).den = D / (Int.gcd D n) := by
  rw [center,← Int.cast_natCast,← Rat.divInt_eq_div,Rat.den_divInt,ite_eq_right (by positivity)]
  simp

lemma center_dvd (hd : 0 < D) (n : ℤ) : (center D n).den ∣ D := by
  rw [center_den hd]
  exact Nat.div_dvd_of_dvd (by exact_mod_cast Int.gcd_dvd_left (D:ℤ) n)

lemma center_surj (hd : 0 < D) (r : ℚ) (hr : r.den ∣ D) :
    ∃ n : ℤ, center D n = r := by
  obtain ⟨k,hk⟩ := hr
  have hp := r.den_pos
  have hb : k ≠ 0 := by intro h; simp [hk,h] at hd
  refine ⟨r.num*k,?_⟩
  rw [center,hk,Int.cast_mul,Int.cast_natCast,Nat.cast_mul,
    mul_div_mul_right _ _ (by positivity),Rat.num_div_den]

end Carries
