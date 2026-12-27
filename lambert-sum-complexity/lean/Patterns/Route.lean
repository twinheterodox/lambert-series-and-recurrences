module
public import Patterns.Draw

@[expose] public section

/- Adapted from C. M. Hong (26 December 2026), Erdős Problem 257,
   Growing Prime-Factor Bounds with a Small Radix. Lean certificate,
   https://doi.org/10.5281/zenodo.25645461 (CC BY 4.0).
   Ported from Lean 4.29 to 4.36 and regrouped by topic. -/

namespace E257.CRT
open Finset Real
noncomputable section
variable {X : ℝ} {W : ℕ}

theorem progression {D : ℝ} (hX : 0 < X) (hD : 1 ≤ D) (hw : 0 < W)
    (hsize : 3*W*D ≤ X) (r : ℕ) :
    ∃ a n : ℕ, a ≡ r [MOD W] ∧ X < a ∧ D ≤ (n:ℝ) ∧
      ∀ z < n, ((a+W*z:ℕ):ℝ) ≤ 2*X := by
  let b := ⌊X/W⌋₊
  have hx : 0 < X := by linarith
  have h1 : (0:ℝ) < W := by exact_mod_cast hw
  have h2 : X < ((b:ℝ)+1)*W := (div_lt_iff₀ h1).mp (Nat.lt_floor_add_one _)
  have h3 : (b:ℝ)*W ≤ X := (le_div_iff₀ h1).mp (Nat.floor_le (by positivity))
  have h4 : ((r%W:ℕ):ℝ) < W := by exact_mod_cast Nat.mod_lt r hw
  have h6 : (b:ℝ) ≥ 2 := by
    apply le_of_mul_le_mul_right _ h1
    linarith [mul_le_mul_of_nonneg_left hD h1.le]
  have h7 : 2 ≤ b := by exact_mod_cast h6
  refine ⟨r%W+W*(b+1),b-1,?_,?_,?_,?_⟩
  · have h8 : r%W ≡ r [MOD W] := Nat.mod_mod _ _
    simpa only [add_zero] using h8.add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right W (b+1)))
  · push_cast; linarith [Nat.cast_nonneg (α:=ℝ) (r%W)]
  · rw [Nat.cast_sub (by omega : 1 ≤ b),Nat.cast_one]
    apply le_of_mul_le_mul_right _ h1
    linarith [mul_le_mul_of_nonneg_left hD h1.le]
  · intro z hz
    have h8 : (z:ℝ)+2 ≤ b := by exact_mod_cast (by omega : z+2 ≤ b)
    push_cast
    linarith [mul_le_mul_of_nonneg_left h8 h1.le]

theorem signed_shift {a D : ℕ} {h : ℕ → ℤ} (ha : 2*√X < a)
    (hd : (D:ℝ) ≤ √X) (hh : ((h 1).natAbs:ℝ) ≤ √X)
    (he : ∀ j : ℕ, h j = h 0 + (D:ℤ)*j) :
    ∃ b : ℕ, 0 < b ∧ (b:ℤ) = a+h 0 ∧ (b:ℝ) ≤ a+√X := by
  have h1 : (h 1).natAbs + D < a := by
    exact_mod_cast (by linarith : ((h 1).natAbs:ℝ) + D < a)
  have h2 := he 1
  push_cast at h2
  have h3 : 0 < (a:ℤ)+h 0 := by omega
  refine ⟨(a+h 0).toNat,by omega,Int.toNat_of_nonneg h3.le,?_⟩
  have h4 : (a+h 0).toNat ≤ a + (h 1).natAbs := by omega
  exact (Nat.cast_le.mpr h4).trans (by push_cast; linarith)
end
end E257.CRT

namespace E257.Grid
open Finset Real CRT Box Sieve
open scoped Classical
noncomputable section
variable {A : Set ℕ} {P : Scale} {K H R t₀ t : ℕ} {β : ℝ}
variable {ι : Type} [Fintype ι]
variable (g : Grid A P K H R t₀ t β)

def L (c : g.I) := g.D c*g.a

theorem lpos (c : g.I) : 0 < g.L c := Nat.mul_pos (g.dpos c) g.seed.pos

theorem terminal (c : g.I) :
    g.L c ∣ g.tab.t.W ∧ ∃ q, At g.tab.t.r g.tab.t.W (g.L c*g.v*q) (g.h c (K+1)) := by
  obtain ⟨y,hy⟩ := At.exists g.modpos (g.r c) (g.h c (K+1))
  obtain ⟨_,he,q,hq,_,hq'⟩ := g.factors hy (by omega) g.tab.room
  rw [hq' le_rfl,g.tab.init.signal] at hq
  have hd := Nat.gcd_dvd_right y g.tab.t.W
  rw [g.core_eq hy,hq] at hd
  refine ⟨hd,g.rem y,?_⟩
  rw [g.ins_diag,hq] at he
  unfold L
  rw [← he, ← g.gcd_rem y]
  exact (g.pin c).previous hy

theorem route (c : g.I) (q a : ℕ)
    (he : (a:ℤ) + g.h c (K+1) = ↑(g.L c*g.v*q))
    (hy : At g.tab.t.r g.tab.t.W (g.L c*g.v*q) (g.h c (K+1))) :
    a ≡ g.r c [MOD g.W] := by
  apply (Nat.modEq_and_modEq_iff_modEq_mul g.cop).mp
  have h := g.pin c
  constructor
  · apply Nat.ModEq.trans _ h.1.symm
    apply Int.natCast_modEq_iff.mp
    apply Int.ModEq.add_right_cancel' (g.h c (K+1))
    rw [he]
    exact hy
  · apply Int.natCast_modEq_iff.mp
    apply Int.ModEq.add_right_cancel' (g.h c (K+1))
    rw [he]
    refine Int.ModEq.trans ?_ (h.2.add (Int.ModEq.refl (g.h c (K+1)))).symm
    rw [sub_add_cancel]
    apply Int.natCast_modEq_iff.mpr
    exact (Nat.modEq_zero_iff_dvd.mpr ((dvd_mul_left _ _).trans (dvd_mul_right _ _))).trans
      (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)).symm

structure Sheet (g : Grid A P K H R t₀ t β) (ι : Type) [Fintype ι] where
  v : ι → ℕ
  seed : ∀ x, Pool.Seed A P R t₀ t g.a (v x)
  guard : ∀ x, (v x).primeFactors ⊆ g.fence
  same : ∀ x, v x ≡ g.v [MOD g.tab.t.W]
  count : Fintype.card ι * g.N = g.M

namespace Sheet
variable {g} (s : Sheet g ι)
def atRow (x : ι) : Grid A P K H R t₀ t β :=
  { g with v := s.v x, seed := s.seed x, guard := s.guard x }

theorem common (c : g.I) :
    ∃ m q : ℕ, 0 < m ∧ g.tab.t.W = g.L c*m ∧
    ∀ x (w : ℕ), w ≡ q [MOD m] →
      At g.tab.t.r g.tab.t.W (g.L c*s.v x*w) (g.h c (K+1)) := by
  obtain ⟨⟨m,hm⟩,q,hq⟩ := g.terminal c
  have hw := g.tab.t.modpos
  rw [hm] at hw
  refine ⟨m,q,Nat.pos_of_ne_zero (right_ne_zero_of_mul hw.ne'),hm,?_⟩
  intro x w he
  have h : g.L c * w ≡ g.L c * q [MOD g.tab.t.W] := hm.symm ▸ he.mul_left' (g.L c)
  rw [mul_right_comm] at hq ⊢
  exact Int.ModEq.trans (Int.natCast_modEq_iff.mpr (h.mul (s.same x))) hq

end Sheet

def start (X : ℝ) := exp (99*log X/100)

theorem quantities {X : ℝ} (hx : 0 < X) (hl : 1 < log X) (hb : 3 ≤ exp (log X/300)) :
    3*exp (log X/300)*exp (98*log X/100) ≤ start X ∧
    3*√X ≤ start X ∧ exp (log X/300)*exp (log X/300)*(2*start X) + √X ≤ 2*X := by
  have hd : 0 < log X := by linarith
  have e : exp (log X/2) = √X := by rw [exp_half,exp_log hx]
  unfold start
  constructor
  · apply le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (exp_pos _).le)
      (exp_pos _).le)
    rw [← exp_add,← exp_add,exp_le_exp]; linarith
  rw [← e]
  constructor
  · apply le_trans (mul_le_mul_of_nonneg_right hb (exp_pos _).le)
    rw [← exp_add,exp_le_exp]; linarith
  rw [mul_left_comm _ 2,← exp_add,← exp_add]
  have he := mul_le_mul_of_nonneg_right hb (exp_pos (log X/300+log X/300+99*log X/100)).le
  rw [← exp_add,show log X/300 + (log X/300+log X/300+99*log X/100) = log X by ring,exp_log hx] at he
  have he' := exp_le_exp.mpr (show log X / 2 ≤ log X by linarith)
  rw [exp_log hx] at he'
  linarith

theorem basepoint (h : Safe g) (hbig : 3 ≤ exp (log P.X/300))
    (c : g.I) {m q n : ℕ} (hm : g.tab.t.W = g.L c*m)
    (hq : start P.X < q) (hmax : ∀ z < n, ((q+m*z:ℕ):ℝ) ≤ 2*start P.X)
    (hy : At g.tab.t.r g.tab.t.W (g.L c*g.v*q) (g.h c (K+1))) :
    ∃ a : ℕ, a ≡ g.r c [MOD g.W] ∧ 2*√P.X < a ∧
      (a:ℤ)+g.h c (K+1) = ↑(g.L c*g.v*q) ∧
      ∀ z < n, ((a+g.W*z:ℕ):ℝ) ≤ 2*P.X := by
  let Y := g.L c*g.v*q
  let d := g.h c (K+1)
  have hx : 0 < P.X := by linarith [h.high]
  obtain ⟨_,hs,he⟩ := quantities hx h.level hbig
  have hd : (d.natAbs:ℝ) ≤ √P.X :=
    (g.tab.shifts (g.idx c) (K+1) (by omega) g.tab.room).trans (by linarith [h.shifts,sqrt_nonneg P.X])
  have hY : 3*√P.X < Y := (hs.trans_lt hq).trans_le
    (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (Nat.mul_pos (g.lpos c) g.seed.nz)))
  have hp : d.natAbs < Y := by exact_mod_cast (show (d.natAbs:ℝ) < Y by linarith [sqrt_nonneg P.X])
  let a := ((Y:ℤ)-d).toNat
  have ha : (a:ℤ)+d = Y := by unfold a; omega
  refine ⟨a,g.route c q a ha hy,?_,ha,?_⟩
  · have h1 : Y ≤ a + d.natAbs := by omega
    have h2 := Nat.cast_le (α:=ℝ) |>.mpr h1
    rw [Nat.cast_add] at h2
    linarith
  · intro z hz
    have h1 : a + g.W*z ≤ g.L c*g.v*(q+m*z) + d.natAbs := by
      rw [W,hm,mul_add,← mul_assoc,mul_right_comm (g.L c) m]
      change a + _ ≤ Y + _ + _
      omega
    refine (Nat.cast_le.mpr h1).trans (le_trans ?_ he)
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul]
    have hl : (g.L c:ℝ) ≤ exp (log P.X/300) :=
      (Nat.cast_le.mpr (Nat.le_of_dvd g.tab.t.modpos (g.terminal c).1)).trans h.modulus
    exact add_le_add (mul_le_mul (mul_le_mul hl g.seed.bound (by positivity) (by positivity))
      (hmax _ hz) (by positivity) (by positivity)) hd

end
end E257.Grid
