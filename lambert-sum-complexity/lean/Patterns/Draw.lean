module
public import Patterns.Pinned

@[expose] public section

/- Adapted from C. M. Hong (26 December 2026), Erdős Problem 257,
   Growing Prime-Factor Bounds with a Small Radix. Lean certificate,
   https://doi.org/10.5281/zenodo.25645461 (CC BY 4.0).
   Ported from Lean 4.29 to 4.36 and regrouped by topic. -/

namespace E257.Grid
open Finset Real CRT Box Sieve
open scoped Classical
noncomputable section
variable {A : Set ℕ} {P : Scale} {K H R t₀ t j x z : ℕ} {β : ℝ}
variable {g : Grid A P K H R t₀ t β}

structure Draw (g : Grid A P K H R t₀ t β) (c : g.I) where
  count : ℕ
  a : g.I → ℕ → ℕ
  m : g.I → ℕ → ℕ
  S : Finset ℕ
  col : Many S (log P.X) g.M count (fun _ => g.W) a
  residue : ∀ i j z, At (g.r c) g.W (val (a i j) g.W z) (g.h i j)
  identity : ∀ i j z, val (a i j) g.W z = g.D i*(m i z+j)
  coherent : ∀ i i' j, g.h i j = g.h i' j → a i j = a i' j
  bounded : ∀ i (j : ℕ), 1 ≤ j → (j:ℝ) ≤ √P.X → Bounded S (log P.X) (a i j) g.W
  small : ∀ i, ∀ z ∈ S, (m i z:ℝ) ≤ 3*P.X

namespace Draw
variable {c : g.I} (d : Draw g c)
def y (i : g.I) (j z : ℕ) := val (d.a i j) g.W z

theorem gcd_y (i : g.I) (j z : ℕ) :
    Nat.gcd (d.y i j z) g.W = Nat.gcd (d.a i j) g.W := Nat.gcd_add_mul_left_left _ _ _

theorem reduced (i : g.I) (j z : ℕ) :
    quotient (d.a i j) g.W z = g.rem (d.y i j z) := by rw [rem,d.gcd_y]; rfl

theorem cop (i : g.I) (hj : 1 ≤ j) (hj' : j ≤ H) (z : ℕ) :
    (quotient (d.a i j) g.W z).Coprime g.tab.t.W := by
  rw [d.reduced]
  exact g.rem_cop (d.residue i j z) hj hj'

theorem signal {i : g.I} (hj : K+1 ≤ j) (hj' : j ≤ H) (z : ℕ) :
    d.m i z+j = Nat.gcd (g.tab.r₀+j) g.tab.W₀ *
      (g.inserted c i j * quotient (d.a i j) g.W z) := by
  rw [d.reduced]
  exact g.value_late (d.residue i j z) hj hj' (d.identity i j z)

theorem diagonal (z : ℕ) :
    d.m c z+K+1 = g.a * (g.v * g.rem (d.y c (K+1) z)) := by
  rw [add_assoc,d.signal (le_refl _) g.tab.room,g.ins_diag,g.tab.init.signal,d.reduced]

theorem diag_upper (hn : ¬Witness A P) (z : ℕ)
    (hg : Good P (d.y c (K+1) z) (g.core c (K+1)))
    (hf : freePart P (g.rem (d.y c (K+1) z)))
    (hc : clean g.fence (g.rem (d.y c (K+1) z))) :
    (F A (d.m c z+K+1):ℝ) ≤ R*(P.U+1)^P.s := by
  have hd : d.m c z+K+1 ∣ d.y c (K+1) z := by
    rw [y,d.identity,add_assoc]
    exact dvd_mul_left _ _
  apply diagonal_cap (a:=g.a) _ hn g.seed.small
  have h1 : g.a ∣ g.tab.t.W := by
    have h2 := Nat.gcd_dvd_right (g.tab.r₀+(K+1)) g.tab.W₀
    rw [g.tab.init.signal] at h2
    exact h2.trans g.tab.t.prev_dvd
  refine ⟨by omega,(Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero hg.nz) hd)).trans hg.size,
    (Nat.cast_le.mpr (Nat.primeFactorsList_sublist_of_dvd hd hg.nz).length_le).trans hg.budget,
    (Nat.cast_le.mpr (Nat.le_of_dvd g.tab.t.modpos h1)).trans (g.tab.modsize.trans g.tiny),
    _,d.diagonal z,?_⟩
  have h2 := g.big_part (c:=c) (i:=c) (j:=K+1) hf hc
  rw [g.ins_diag] at h2
  exact h2
end Draw
end
end E257.Grid
namespace E257.Grid
open Finset Real CRT Box Sieve
open scoped Classical
noncomputable section
variable {A : Set ℕ} {P : Scale} {K H R t₀ t : ℕ} {β : ℝ}

structure SampleSpace (g : Grid A P K H R t₀ t β) : Prop where
  high : 100 ≤ P.X
  modulus : (g.tab.t.W:ℝ) ≤ exp (log P.X/300)
  shifts : 2 * exp (3*(H:ℝ)^14) ≤ √P.X
  room : Sieve.Room (log P.X) g.M (Sieve.depth (log P.X))
  level : 1 < log P.X

end
end E257.Grid
namespace E257.Grid
open Finset Real CRT Box Sieve
open scoped Classical
noncomputable section
variable {A : Set ℕ} {P : Scale} {K H R t₀ t j z : ℕ} {β : ℝ}

def cutSize (N K : ℕ) := 200000*N*(K+1)^4
def limit (g : Grid A P K H R t₀ t β) := exp (log P.X / cutSize g.M K)
def cost (g : Grid A P K H R t₀ t β) :=
  badCost g.fence g.limit (√(3*P.X)) (exp (-3*log P.X/4))

structure Safe (g : Grid A P K H R t₀ t β) : Prop extends SampleSpace g where
  root : (K:ℝ)+1 ≤ √P.X
  length : K+1 ≤ Sieve.depth (log P.X)
  large : P.Z ≤ g.limit
  price : (g.M:ℝ)*(K+1)*g.cost ≤ 1/2
  budget : ((initialCost R K + factorCost P.s g.N t₀ t + 2*cutSize g.M K:ℕ):ℝ) ≤ P.U

variable {g : Grid A P K H R t₀ t β} {c : g.I}
namespace Draw
variable (d : Draw g c)

def active (g : Grid A P K H R t₀ t β) := (univ : Finset g.I) ×ˢ Icc 1 (K+1)
def goodSet := d.S.filter fun z =>
  ∀ p ∈ active g, clean g.fence (quotient (d.a p.1 p.2) g.W z)

theorem cut_eq (h : Safe g) :
    Z (log P.X) g.M (Sieve.depth (log P.X)) (K+1) = g.limit := by
  rw [Z,cut,divisor_low h.length,limit,cutSize]
  push_cast; rfl

theorem cut_pos (g : Grid A P K H R t₀ t β) : 0 < (cutSize g.M K:ℝ) := by
  have := g.mpos
  unfold cutSize
  positivity

theorem is_rough (h : Safe g) (i : g.I) (hj : 1 ≤ j) (hj' : j ≤ K+1)
    (hz : z ∈ d.S) : rough g.limit (quotient (d.a i j) g.W z) := by
  rw [← cut_eq h]
  intro p hp hd
  have hpW := hp.coprime_iff_not_dvd.mp ((d.cop i hj (hj'.trans g.tab.room) z).of_dvd_left hd)
  have hl : 2*g.M*j < p := by
    by_contra! hle
    exact hpW ((g.tab.small p hp (hle.trans
      (Nat.mul_le_mul (Nat.mul_le_mul_left _ g.height) (hj'.trans g.tab.room)))).trans g.tab.t.prev_dvd)
  by_contra! hu
  exact d.col.avoids i j hj (hj'.trans h.length) z hz p hp hd hl (hu.trans
    (Z_anti (zero_lt_one.trans h.level) g.mpos (depth_pos h.level) hj hj'))

theorem bound (h : Safe g) (i : g.I) (hj : 1 ≤ j) (hj' : j ≤ K+1) :
    Bounded d.S (log P.X) (d.a i j) g.W :=
  d.bounded _ _ hj ((by exact_mod_cast hj' : (j:ℝ) ≤ K+1).trans h.root)

theorem good_event (h : Safe g) (hz : z ∈ d.goodSet) (i : g.I)
    (hj : 1 ≤ j) (hj' : j ≤ K+1) :
    Good P (d.y i j z) (g.core i j) ∧ freePart P (g.rem (d.y i j z)) ∧
    clean g.fence (g.rem (d.y i j z)) := by
  obtain ⟨hz,hclean⟩ := mem_filter.mp hz
  have hclean' : clean g.fence (quotient (d.a i j) g.W z) :=
    hclean (i,j) (mem_product.mpr ⟨mem_univ _,mem_Icc.mpr ⟨hj,hj'⟩⟩)
  have hr := d.is_rough h i hj hj' hz
  rw [d.reduced] at hclean' hr
  have hf : freePart P (g.rem (d.y i j z)) :=
    ⟨hclean'.1,fun p hp hd => ⟨h.large.trans_lt (hr p hp hd),fun hmem => hclean'.2 p hp hd (g.base hmem)⟩⟩
  have hx : 0 < P.X := by linarith [h.high]
  have hs : 0 < d.y i j z ∧ (d.y i j z:ℝ) ≤ 3*P.X := by
    simpa only [y,exp_log hx] using d.bound h i hj hj' z hz
  refine ⟨g.good (d.residue i j z) hj hj' hs.1 hs.2 ?_ hf hclean',hf,hclean'⟩
  have hy := g.gcd_rem (d.y i j z)
  have h0 : 0 < g.rem (d.y i j z) :=
    Nat.pos_of_ne_zero (right_ne_zero_of_mul (hy.symm.trans_ne hs.1.ne'))
  have hb := g.gcd_length (d.residue i j z) hj'
  have h1 : (g.rem (d.y i j z):ℝ) ≤ 3*P.X :=
    (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans hs.2
  have h2 := (rough_length h0.ne' hr).trans (log_le_log (by positivity) h1)
  rw [log_mul (by norm_num) hx.ne',← mul_div_assoc,div_le_iff₀ (cut_pos g)] at h2
  have h3 : Ω (g.rem (d.y i j z)) ≤ 2*cutSize g.M K := by
    have hlog := log_le_log (by norm_num : (0:ℝ)<3) (by linarith [h.high] : 3 ≤ P.X)
    suffices h4 : ((g.rem (d.y i j z)).primeFactorsList.length:ℝ) ≤ 2*cutSize g.M K by
      unfold Ω; exact_mod_cast h4
    apply le_of_mul_le_mul_right _ (by linarith [h.level] : 0 < log P.X)
    linarith [mul_le_mul_of_nonneg_right hlog (cut_pos g).le]
  refine le_trans (Nat.cast_le.mpr ?_) h.budget
  have h4 := Ω_mul (Nat.gcd_pos_of_pos_right (d.y i j z) g.modpos) h0
  rw [← hy] at h4
  rw [h4]
  exact Nat.add_le_add hb h3
end Draw
end
end E257.Grid
namespace E257.Grid
open Finset Box
open scoped Classical
noncomputable section
variable {A : Set ℕ} {P : Scale} {K H R t₀ t j l : ℕ} {β : ℝ}
variable {g : Grid A P K H R t₀ t β} {c : g.I}

theorem Draw.cop_path (d : Draw g c) (i : g.I) (hj : 1 ≤ j) (hj' : j ≤ H) (z : ℕ) :
    (d.m i z+j).Coprime (g.D i) := by
  obtain ⟨_,h1,q,hq,hco,_⟩ := g.factors (d.residue i j z) hj hj'
  have he := g.gcd_rem (d.y i j z)
  rw [show Nat.gcd (d.y i j z) g.W = _ from h1,hq, mul_assoc, mul_assoc] at he
  have h2 := d.identity i j z
  rw [show d.m i z+j = q*(g.inserted c i j * g.rem (d.y i j z)) from
    Nat.eq_of_mul_eq_mul_left (g.dpos i) (h2.symm.trans he)]
  apply hco.mul_left
  apply Nat.Coprime.mul_left
  · exact (g.cop.symm.of_dvd_right (g.dvd i)).of_dvd_left (g.ins_dvd c i j)
  · exact (g.rem_cop (d.residue i j z) hj hj').of_dvd_right
      (g.dvd i)

theorem paths (h : Safe g) (code : ℕ → ℕ → g.I → Fin g.rankCount)
    (hc : ∀ j < K, ∀ l < P.s, ∀ i i', code j l i = code j l i' →
      g.h i (j+1) = g.h i' (j+1) ∧ ∀ u ≠ l, g.lab i u = g.lab i' u) (d : ∀ c : g.I, Draw g c) (z : g.I → ℕ)
    (hz : ∀ c, z c ∈ (d c).goodSet) :
    ∃ p : Paths P K g.N g.rankCount, p.lab = g.lab ∧ p.core = (fun i j => g.core i (j+1)) ∧
    p.code = code ∧ ∀ i c, p.start i c = (d c).m i (z c) := by
  refine ⟨⟨fun i c => (d c).m i (z c),
    fun i c j l => speed (g.lab i) l * ((d c).m i (z c)+(j+1)), g.lab,
    fun i j => g.core i (j+1), code, g.labels, ?_,?_,?_,?_,?_⟩,rfl,rfl,rfl,fun _ _ => rfl⟩
  · intro i c j _
    simp [speed,add_assoc]
  · intro i c j _ l hl
    exact (Nat.mul_pos (g.prefix_pos i hl) (by omega)).ne'
  · intro i c j hj l hl
    constructor
    · simp only [speed]
      rw [prod_range_succ]; ring
    apply Nat.Coprime.mul_left
    · apply Nat.Coprime.prod_left
      intro k hk
      have hk := mem_range.mp hk
      exact (g.labels i).disj k (hk.trans hl) l hl hk.ne
    · exact ((d c).cop_path (j:=j+1) i (by omega) (by have := g.tab.room; omega) (z c)).of_dvd_right
        (lab_dvd hl (g.lab i))
  · intro i c j hj
    change Good P (g.D i * _) _
    rw [← (d c).identity]
    exact ((d c).good_event h (hz c) i (by omega) (by omega)).1
  · intro j hj l hl i i' hcc
    obtain ⟨hh,hlab⟩ := hc j hj l hl i i' hcc
    refine ⟨fun c => g.same_prefix i i' hl hlab ?_,fun u hu => hlab u hu.ne⟩
    rw [← (d c).identity,← (d c).identity,(d c).coherent i i' _ hh]
end
end E257.Grid
