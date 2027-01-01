module
public import Multiplicity.Scale

@[expose] public section
namespace Multiplicity.Primes
open Finset E257.Sieve Real Filter
noncomputable section

/-- Weak dyadic lower bound from the prime number theorem. -/
def DyadicPNT : Prop := ∀ᶠ X : ℕ in atTop,
  (X:ℝ) ≤ 2*log X*(primes X).card

/-- Maynard's estimate as stated in the paper, with the implied constant
absorbed by decreasing γ. A dummy prime above the cutoff may be used
when there is no exceptional prime. The error majorant is extended by
zero outside the specified moduli. -/
def Maynard : Prop := ∃ γ : ℝ, 0 < γ ∧ ∀ B : ℕ, ∀ᶠ X : ℕ in atTop,
  ∃ e : ℕ, e.Prime ∧ B < e ∧ ∃ err : ℕ → ℝ, (∀ m, 0 ≤ err m) ∧
    (∀ m : ℕ, exp (log X/3) < (m:ℝ) → err m = 0) ∧
    (∀ m a : ℕ, 0 < m → m.Coprime e → (m:ℝ) ≤ exp (log X/3) → a.Coprime m →
      |classCount (primes X) m a - ((primes X).card:ℝ)/m.totient| ≤ err m) ∧
    ∑ m ∈ Icc 1 ⌊exp (log X/3)⌋₊, err m ≤ X * exp (-γ*√(log X))

variable {F : Distribution} {W J X r : ℕ} {γ T : ℝ} {R : Rules}

theorem total_error (hw : 0 < W) (hz : ∀ m : ℕ, F.Y < (m:ℝ) → F.err m = 0) (q : ℕ) :
    bank F W q ≤ ∑ m ∈ Icc 1 ⌊F.Y⌋₊, F.err m := by
  let U := q.divisors.filter (fun d => W*d ≤ ⌊F.Y⌋₊)
  have hs : U.image (W*·) ⊆ Icc 1 ⌊F.Y⌋₊ := by
    intro m hm
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hm
    obtain ⟨hd,hl⟩ := mem_filter.mp hd
    exact mem_Icc.mpr ⟨Nat.mul_pos hw (Nat.pos_of_mem_divisors hd),hl⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun m _ _ => F.nn m))
  rw [sum_image (show Set.InjOn (W*·) ↑U from fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left hw h)]
  -- The sum over omitted divisors vanishes.
  exact (sum_subset (show U ⊆ q.divisors from filter_subset _ _) (f:=fun d => F.err (W*d))
    (fun d hd hn => hz _ (lt_of_not_ge fun h => hn (mem_filter.mpr ⟨hd,Nat.le_floor h⟩)))).ge

structure Input (W J X : ℕ) (T γ : ℝ) (F : Distribution) : Prop where
  scale : Scale W J γ T
  pos : 0 < W
  expT : exp T = X
  Y : F.Y = exp (T/3)
  eq : F.S = primes X
  prime : F.e.Prime
  large : W < F.e
  pnt : (X:ℝ) ≤ 2*T*F.S.card
  errors : ∀ q, bank F W q ≤ X*exp (-γ*√T)

theorem inputs (pnt : DyadicPNT) (bv : Maynard) (hw : 0 < W) (B : ℕ) :
    ∀ᶠ X : ℕ in atTop, ∃ (γ : ℝ) (F : Distribution),
      Input W (steps (log X)) X (log X) γ F ∧ B < F.e := by
  obtain ⟨γ,hγ,bv⟩ := bv
  filter_upwards [pnt,bv (W+B),eventually_gt_atTop 0,
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (scales W hγ)]
    with X hp h hx hs
  obtain ⟨e,he,he',err,hn,hz,hi,hm⟩ := h
  let F : Distribution := ⟨primes X,e,exp (log X/3),err,hn,by
    intro m a h1 h2 h3 h4
    simpa [count,classCount,← sum_boole] using hi m a h1 h2 h3 h4⟩
  refine ⟨γ,F,⟨hs,hw,exp_log (by positivity),rfl,rfl,he,show W < e by omega,
    hp,fun q => (total_error (F:=F) hw hz q).trans hm⟩,show B < e by omega⟩

theorem Input.lower (g : Input W J X T γ F)
    (h : Setting F R (inclZero R) W T 8 J) (hr : r.Coprime W) :
    X * density R (remove (bands T 8 J) W) ≤
      4*T*W.totient*(sift F.S W r R (remove (bands T 8 J) W)).card ∧
    level T * level T ≤ (sift F.S W r R (remove (bands T 8 J) W)).card := by
  have sc := g.scale
  have ht := zero_lt_one.trans sc.big
  have hn : 0 < 8 := by decide
  have hw := g.pos
  have hφ := Nat.totient_pos.mpr hw
  have hv := h.adm.chain_valid ht hn sc.pos (show 0<1 by decide) (show 1+2*J ≤ 2*J+1 by omega)
  let s := remove (bands T 8 J) W
  let V := density R s
  let b := budget J
  let S := sift F.S W r R s
  have hm : exp (-b) ≤ V := by
    have hh := (h.adm.estimates (l:=2*J) ht hn sc.pos (show 0<1 by decide) (by omega)).1
    push_cast at hh
    exact le_trans (by unfold b budget; rw [neg_mul] at hh; exact hh)
      (compare_density hv h.major)
  have hv0 : 0 ≤ V := (exp_pos _).le.trans hm
  have hc : W.Coprime F.e := (g.prime.coprime_iff_not_dvd.mpr
    (fun hd => g.large.not_ge (Nat.le_of_dvd hw hd))).symm
  have hy : W * exp (T/10) ≤ F.Y := by
    rw [g.Y]
    refine (mul_le_mul_of_nonneg_right sc.wide (exp_pos _).le).trans ?_
    rw [edge,← exp_add,exp_le_exp]
    linarith
  have hmain : X*exp (-b) ≤ (X:ℝ)*V :=
    mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg _)
  have hpnt : X*V ≤ 2*T*W.totient*((F.S.card:ℝ)/W.totient * V) := by
    convert mul_le_mul_of_nonneg_right g.pnt hv0 using 1
    field_simp
  have hcst : 16*T*W.totient ≤ exp b :=
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.totient_le W)) (by positivity)).trans sc.cost
  have he : 8*exp b * bank F W (mods s).prod ≤ (F.S.card:ℝ)/W.totient*V := by
    apply (mul_le_mul_iff_right₀ (show 0 < 2*T*(W.totient:ℝ) by positivity)).mp
    refine le_trans ?_ (hmain.trans hpnt)
    rw [show 2*T*W.totient*(8*exp b*bank F W (mods s).prod) =
      16*T*W.totient*exp b*bank F W (mods s).prod by ring]
    refine (mul_le_mul (mul_le_mul_of_nonneg_right hcst (exp_pos _).le)
      (g.errors _) (bank_nn _ _ _) (by positivity)).trans ?_
    rw [← exp_add,mul_left_comm,← exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by
      have hh : 3*b ≤ γ*√T := sc.fit
      linarith)) (Nat.cast_nonneg _)
  have hl : (F.S.card:ℝ)/W.totient*V ≤ 2*S.card := h.lower ht hn sc.pos hw hr hc hy he
  have hh : X*V ≤ 4*T*W.totient*S.card := by
    linarith only [hpnt,mul_le_mul_of_nonneg_left hl (show 0 ≤ 2*T*(W.totient:ℝ) by positivity)]
  refine ⟨hh,?_⟩
  apply (mul_le_mul_iff_right₀ (show 0 < 4*T*(W.totient:ℝ) by positivity)).mp
  refine le_trans ?_ (hmain.trans hh)
  refine (mul_le_mul_of_nonneg_right (le_trans (by
    linarith [show 0 ≤ T*(W.totient:ℝ) by positivity]) hcst) (by unfold level; positivity :
      0 ≤ level T*level T)).trans ?_
  rw [level,← exp_add,← exp_add,← g.expT,← exp_add,exp_le_exp]
  unfold b
  linarith [sc.short]

end
end Multiplicity.Primes
