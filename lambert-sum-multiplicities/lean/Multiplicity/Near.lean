module
public import Multiplicity.Places
public import Multiplicity.PNT

@[expose] public section
namespace Multiplicity.Lower
open LargeBases Finset Primes Filter
noncomputable section

variable {f : ℕ → ℕ} {b t m L h p s V W r k C : ℕ} {z K : ℝ}

theorem positive (hb : 2 ≤ b) (hm : 0 < m) (hmb : m ≤ b)
    (hk : 2*K ≤ k) (hs : 2*(L*2^t)+k < s) (hc : L*2^(s*t+t)+L*2^t+k ≤ C)
    (hd : (↑(s*m:ℕ):ℝ) - 2*↑(L*2^t*m:ℕ) - 2*K ≤ b*delta f b h p ∧
      (b:ℝ)*delta f b h p ≤ ↑(L*2^(s*t+t)*b:ℕ) + (↑(L*2^t*m:ℕ):ℝ) + 2*K)
    (he : ∃ w : ℤ, (f (h*p^2):ℝ) + delta f b h p = b*(w:ℝ)) : b ≤ f (h*p^2)+C := by
  have hl : 2*(L*2^t*m)+k < s*m := by
    have ha := Nat.mul_lt_mul_of_pos_right hs hm
    rw [add_mul,mul_assoc 2] at ha
    exact (Nat.add_le_add_left (le_mul_of_one_le_right (Nat.zero_le k) hm) _).trans_lt ha
  have hu : L*2^(s*t+t)*b+L*2^t*m+k ≤ b*C := by
    apply le_trans _ (Nat.mul_le_mul_left b hc)
    rw [mul_comm b,add_mul,add_mul]
    exact Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul_left _ hmb))
      (le_mul_of_one_le_right (Nat.zero_le k) (by omega))
  obtain ⟨hd₁,hd₂⟩ := hd
  have hp : (0:ℝ) < b := by positivity
  have hg : 0 < delta f b h p := by
    apply pos_of_mul_pos_right _ hp.le
    have ha := Nat.cast_lt (α:=ℝ) |>.mpr hl
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at ha
    linarith
  have hu' : delta f b h p ≤ C := by
    apply (mul_le_mul_iff_right₀ hp).mp
    have ha := Nat.cast_le (α:=ℝ) |>.mpr hu
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_mul b] at ha
    linarith
  obtain ⟨w,hw⟩ := he
  have hw' : (0:ℝ) < w := pos_of_mul_pos_right
    (by rw [← hw]; positivity : 0 < (b:ℝ)*w) hp.le
  have hw₀ : 0 < w := by exact_mod_cast hw'
  have hw₁ : (1:ℝ) ≤ w := by exact_mod_cast (by omega : (1:ℤ) ≤ w)
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [Nat.cast_add]
  linarith [le_mul_of_one_le_right hp.le hw₁]

theorem near (bv : Maynard) (hd : Data f b b) (hl : 0 < L) (he : 2 ∣ L)
    (ht : quota ≤ t) (hm : 0 < m) (ho : ∀ z, Recurs f L t m z)
    (hf : ∀ c, c ∣ L → ∀ w, Cof z t w → 1 < w → f (c*w) ≤ m)
    (hk : 2*(8*Primes.cap (allowance L)) ≤ k)
    (hs : 2*(L*2^t)+k < s) (hc : L*2^(s*t+t)+L*2^t+k ≤ C) :
    ∃ n, b ≤ f n+C := by
  obtain ⟨N,D,hD,hper⟩ := hd.period
  obtain ⟨U,B,g⟩ := splitBase hD hl he
  let Z := max z (max 5 (↑(U*B:ℕ):ℝ))
  obtain ⟨V,hv,hp⟩ := pack hl ho s Z
  obtain ⟨h,r,q⟩ := g.frame hv ((le_max_right _ _).trans (le_max_right _ _))
    ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨X,hX,hn,hH⟩ := ((sampling Primes.dyadic bv q.width q.prime.pos
    (dvd_mul_left _ _) q.unit q.clean (q.later le_rfl) (tame_allowance L) z).and
    ((eventually_ge_atTop N).and (eventually_ge_atTop h))).exists
  obtain ⟨p,hp₁,_,hit⟩ := hX
  obtain ⟨c,_,w,_,_,hmw⟩ := ho 1
  refine ⟨h*p^2,positive hd.base hm (hmw.trans (hd.bound _)) hk hs hc ?_ ?_⟩
  · exact compare hd hl he hf (hv.weaken (le_max_left _ _) le_rfl) hp ht hit q.table
  exact residue hd hper q.prime hit.1 (hH.trans_lt hp₁) (hn.trans_lt hp₁) (q.periodic hit.2.1)

theorem lower (bv : Maynard) : ∃ C : ℕ, ∀ b M : ℕ, 2 ≤ b → ∀ f, Data f b M → b ≤ M+C := by
  obtain ⟨L,t,hl,he,ht,hf⟩ := layers quota
  let k := ⌈2*(8*Primes.cap (allowance L))⌉₊
  let s := 2*(L*2^t)+k+1
  refine ⟨L*2^(s*t+t)+L*2^t+k,fun b M hb f hd => ?_⟩
  rcases le_or_gt b M with h|h
  · exact h.trans (Nat.le_add_right _ _)
  have hd' : Data f b b := ⟨hb,fun i => (hd.bound i).trans h.le,hd.inf,hd.rat⟩
  obtain ⟨m,hm,ho,z,hz⟩ := hf f b hd'
  obtain ⟨n,hn⟩ := near bv hd' hl he ht hm ho hz (Nat.le_ceil _) (Nat.lt_succ_self _) le_rfl
  exact hn.trans (Nat.add_le_add_right (hd.bound _) _)

end
end Multiplicity.Lower
