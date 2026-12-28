module
public import Carries.Projection
public import Carries.Stabilize

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open scoped Classical

variable {d D J : ℕ} {u v : Cut}

lemma same_add_mul (h : d ∣ J) (u w : Cut) : Same d (u+J*w) u := by
  intro hd
  rw [map_add,map_mul,map_natCast,(ZMod.natCast_eq_zero_iff _ _).mpr h,zero_mul,add_zero]

lemma mul_rep (hd : 0 < d) (hu : Hits (d.gcd J) u) : ∃ w : Cut, Same d u (J*w) := by
  have hg := Nat.gcd_pos_of_pos_left J hd
  have hm := (same_rep hd u).mono hd (Nat.gcd_dvd_left d J)
  obtain ⟨k,hk⟩ := (hits_nat hg (rep d hd u)).mp ((hits_cyl _ hm) ▸ hu)
  refine ⟨(d.gcdB J:Cut)*k,fun h => ?_⟩
  have he := congrArg (Int.cast : ℤ → ZMod d) (Nat.gcd_eq_gcd_ab d J)
  rw [Int.cast_natCast,Int.cast_add,Int.cast_mul,Int.cast_mul,Int.cast_natCast,Int.cast_natCast,
    ZMod.natCast_self,zero_mul,zero_add] at he
  rw [same_rep hd u h,map_natCast,hk,Nat.cast_mul,he,map_mul,map_mul,map_natCast,map_intCast,
    map_natCast,mul_assoc]

lemma proj_atom (hd : 0 < D) (ha : d ∣ D) (J) (x : ℝ) :
    Val J (proj D J fun u => if Hits d u then x else 0) := by
  let f := fun u => if Hits d u then x else 0
  have hp := Nat.pos_of_dvd_of_pos ha hd
  have hf : Cyl d f := by
    intro u v he
    simp only [f,hits_cyl d he]
  have hc : Cyl d (proj D J f) := by
    intro u v he
    unfold proj
    congr 1
    exact funext fun _ => hf (he.add _)
  have h1 (u : Cut) (hu : Hits (d.gcd J) u) : proj D J f u = proj D J f 0 := by
    obtain ⟨w,hw⟩ := mul_rep hp hu
    rw [hc hw,← zero_add ((J:Cut)*w),proj_shift (hf.mul hd ha) hd]
  have h0 (u : Cut) (hu : ¬ Hits (d.gcd J) u) : proj D J f u = 0 := by
    have hh (i : ℕ) : ¬ Hits d (u+J*(i:Cut)) := by
      intro h
      apply hu
      rw [← hits_cyl _ (same_add_mul (Nat.gcd_dvd_right d J) u (i:Cut))]
      exact h.of_dvd (Nat.gcd_pos_of_pos_left J hp) (Nat.gcd_dvd_left d J)
    simp [proj,f,hh,mean_const hd]
  intro u v he
  change proj D J f u = proj D J f v
  have ht := he _ (Nat.gcd_dvd_right d J)
  by_cases h : Hits (d.gcd J) u
  · rw [h1 u h,h1 v (ht.mp h)]
  rw [h0 u h,h0 v (mt ht.mpr h)]

lemma Val.proj {f : Cut → ℝ} (hf : Val D f) (hd : 0 < D) (J) :
    Val J (Carries.proj D J f) := by
  obtain ⟨c,rfl⟩ := hf.expand hd
  intro u v he
  unfold Carries.proj table
  rw [mean_sum,mean_sum]
  exact sum_congr rfl fun d h => proj_atom hd (Nat.dvd_of_mem_divisors h) J (c d) he

end Carries
