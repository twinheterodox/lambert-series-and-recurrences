module
public import Multiplicity.Later

@[expose] public section
namespace Multiplicity.Primes
open Finset E257.Sieve Real Filter LargeBases
noncomputable section

variable {d D U B V h r W : ℕ}

structure Table (W r h d V : ℕ) : Prop where
  a : fixed W r (1,false) 1 = 2
  b : fixed W r (1,true) 1 = 2
  c : fixed W r (h,false) 1 = d
  m : fixed W r (h,true) 1 = d*V

theorem Frame.table (g : Frame D d U B V h r) :
    Table (modulus U B V h) r h d V := by
  have hu := g.start.of_dvd (dvd_mul_right U B)
  have hb := g.start.of_dvd (dvd_mul_left B U)
  have hh : h ≡ 0 [MOD h] := Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)
  have hd : d ∣ U := (dvd_pow_self _ (by decide : 2≠0)).trans g.square
  have hd₂ : 2 ∣ U := g.even.trans hd
  have h₂ : Nat.gcd 2 B = 1 := g.right.of_dvd_left g.even
  have h₂h : Nat.gcd 2 h = 1 := g.sep.of_dvd_left
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd₂ _) _)
  have hg : Nat.gcd (h*r+1) (V^2) = 1 := by
    have hm := g.mixed.add_right 1
    rw [show 2*(h*r)+1+1 = 2*(h*r+1) by ring] at hm
    have hc : (V+1).Coprime (V^2) := (by simp : Nat.Coprime (V+1) V).pow_right _
    exact (Nat.coprime_mul_iff_left.mp (unitMod hm hc)).2
  have hm := g.marked.gcd_eq
  rw [Nat.gcd_eq_left (dvd_pow_self _ (by decide : 2≠0))] at hm
  have he := (g.mid.add_right 1).gcd_eq.trans (g.free 3 (by decide) (by decide)).gcd_eq_one
  have he' := ((g.mid.pow 2).add_right 1).gcd_eq.trans (g.free 5 (by decide) (by decide)).gcd_eq_one
  have hu' : r^2 ≡ 1 [MOD U] := by simpa using hu.pow 2
  have hb' : r^2 ≡ 1 [MOD B] := by simpa using hb.pow 2
  have hh' : r^2 ≡ 1 [MOD h] := by simpa using g.last.pow 2
  constructor <;> simp only [fixed,poly,Bool.false_eq_true,↓reduceIte,one_mul]
  · rw [g.factor hu hb g.last,he]
    norm_num [Nat.gcd_eq_left hd₂,h₂,h₂h]
  · rw [g.factor hu' hb' hh',he']
    norm_num [Nat.gcd_eq_left hd₂,h₂,h₂h]
  · have ht : h*r ≡ d-1 [MOD U] := by simpa using g.first.mul hu
    have hs : h*r ≡ 1 [MOD B] := by simpa using g.second.mul hb
    have hp : h*r ≡ 0 [MOD h] := by simpa using hh.mul g.last
    rw [g.factor ht hs hp,hg,Nat.sub_add_cancel g.large,Nat.gcd_eq_left hd]
    norm_num [h₂]
  · have ht : h*r^2 ≡ d-1 [MOD U] := by simpa using g.first.mul hu'
    have hs : h*r^2 ≡ 1 [MOD B] := by simpa using g.second.mul hb'
    have hp : h*r^2 ≡ 0 [MOD h] := by simpa using hh.mul hh'
    rw [g.factor ht hs hp,hm,Nat.sub_add_cancel g.large,Nat.gcd_eq_left hd]
    norm_num [h₂]

theorem Frame.clean (g : Frame D d U B V h r) : Clean (modulus U B V h) r h := by
  refine ⟨fun p hp hle => dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (g.small p hp hle) _) _,?_⟩
  have hd : d^2 ∣ U*B := dvd_mul_of_dvd_left g.square _
  have hd' : d^2 ∣ modulus U B V h := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
  have he := (pow_dvd_pow_of_dvd g.even 2).trans hd'
  rintro ⟨a,b⟩ hi
  have hm : a = 1 ∨ a = h := by simpa using (mem_product.mp hi).1
  rcases hm with rfl|rfl <;> cases b
  · rw [g.table.a]; exact he
  · rw [g.table.b]; exact he
  · rw [g.table.c]; exact hd'
  · rw [g.table.m,mul_pow]
    exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul hd (dvd_refl _)) _

end
end Multiplicity.Primes
