module
public import Patterns.Tables
public import Patterns.Multiple
public import Patterns.Corners

@[expose] public section

/- Adapted from C. M. Hong (26 December 2026), Erdős Problem 257,
   Growing Prime-Factor Bounds with a Small Radix. Lean certificate,
   https://doi.org/10.5281/zenodo.25645461 (CC BY 4.0).
   Ported from Lean 4.29 to 4.36 and regrouped by topic. -/

namespace E257.Pool
open Finset Real Filter
open scoped Classical
noncomputable section
variable {A : Set ℕ} {P : Scale} {R t₀ t a v : ℕ} {M η : ℝ} {E : Finset ℕ}

theorem free_mul {x y : ℕ} (hx : freePart P x) (hy : freePart P y) (hc : Nat.Coprime x y) :
    freePart P (x*y) := by
  refine ⟨(Nat.squarefree_mul hc).mpr ⟨hx.1,hy.1⟩,fun p hp hd => ?_⟩
  exact (hp.dvd_mul.mp hd).elim (hx.2 _ hp) (hy.2 _ hp)

theorem free_one (P : Scale) : freePart P 1 :=
  ⟨squarefree_one,fun _ hp hd => (hp.not_dvd_one hd).elim⟩

structure Seed (_A : Set ℕ) (P : Scale) (R t₀ t a v : ℕ) : Prop where
  pos : 0 < a
  small : a ≤ R
  nz : 0 < v
  free : freePart P v
  budget : Ω v ≤ t₀*t
  bound : (v:ℝ) ≤ exp (log P.X/300)
end
end E257.Pool
namespace E257
open Finset
open scoped Classical
noncomputable section
variable {P : Scale} {A : Set ℕ} {a n d e : ℕ}

/-- Products of at most s elements taken from S. -/
def products (S : Finset ℕ) : ℕ → Finset ℕ
  | 0 => {1}
  | s+1 => ((insert 1 S) ×ˢ products S s).image (fun z => z.1*z.2)

theorem products_card (S : Finset ℕ) (s : ℕ) :
    (products S s).card ≤ (S.card+1)^s := by
  induction s with
  | zero => simp [products]
  | succ s ih =>
    rw [products,pow_succ']
    exact card_image_le.trans (by rw [card_product]; exact Nat.mul_le_mul (card_insert_le _ _) ih)

theorem products_mem {S V : Finset ℕ} (hs : V ⊆ S) {s : ℕ} (hv : V.card ≤ s) :
    (∏ p ∈ V, p) ∈ products S s := by
  induction s generalizing V with
  | zero =>
    have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero hv)
    simp [he,products]
  | succ s ih =>
    rw [products]
    by_cases h : V.Nonempty
    · obtain ⟨p,hp⟩ := h
      have h1 := ih ((erase_subset p V).trans hs) (by rw [card_erase_of_mem hp]; omega)
      exact mem_image.mpr ⟨(p,_),mem_product.mpr ⟨mem_insert_of_mem (hs hp),h1⟩,mul_prod_erase V (fun p => p) hp⟩
    · have h1 := ih hs (by rw [not_nonempty_iff_eq_empty.mp h,card_empty]; omega)
      exact mem_image.mpr ⟨(1,_),mem_product.mpr ⟨mem_insert_self _ _,h1⟩,one_mul _⟩

theorem divisor_budget (hg : Good P n a) (hnow : ¬Witness A P)
    (hd : d ∣ n) (ha : d ∈ A) (hn : ¬d ∣ a) : d.primeFactors.card ≤ P.s := by
  by_contra! h
  obtain ⟨e,he,hsq,hpr⟩ := hg.split
  have hd0 : d ≠ 0 := ne_zero_of_dvd_ne_zero hg.nz hd
  have hc : a ≠ 0 := by intro H; exact hg.nz (by rw [he,H,zero_mul])
  obtain ⟨u,r,hu,hr,hur⟩ := Nat.dvd_mul.mp (he ▸ hd : d ∣ a * e)
  have hr0 : r ≠ 0 := by intro H; exact hd0 (by rw [← hur,H,mul_zero])
  have hr1 : r ≠ 1 := by intro H; apply hn; rw [← hur,H,mul_one]; exact hu
  apply hnow
  refine ⟨d,ha,le_trans ?_ hg.size,h,List.toFinset_card_le _,le_trans ?_ hg.budget,
    u,r,hur.symm,le_trans ?_ hg.small,by omega,hsq.squarefree_of_dvd hr,?_⟩
  · exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hg.nz) hd
  · exact_mod_cast (Nat.primeFactorsList_sublist_of_dvd hd hg.nz).length_le
  · exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero hc) hu
  · exact fun q hq hqr => hpr q hq (hqr.trans hr)

/-- The small divisor can be encoded separately. We allow tau(a) times
    the number of large parts, sufficient since a is bounded. -/
theorem diagonal_cap (hg : Good P n a) (hnow : ¬Witness A P) (ha : a ≤ d) :
    (F A n:ℝ) ≤ d * (P.U + 1)^P.s := by
  obtain ⟨e,he,hsq,_⟩ := hg.split
  have hc : a ≠ 0 := by intro H; exact hg.nz (by rw [he,H,zero_mul])
  let T := products n.primeFactors P.s
  have hs : n.divisors.filter (· ∈ A) ⊆
      (a.divisors ×ˢ T).image (fun z => z.1*z.2) := by
    intro k hk
    obtain ⟨hk,hkA⟩ := mem_filter.mp hk
    have hkn := (Nat.mem_divisors.mp hk).1
    by_cases hka : k ∣ a
    · have h1 : 1 ∈ T := by
        simpa using (products_mem (S:=n.primeFactors) (V:=∅) (empty_subset _) (s:=P.s) (by simp))
      exact mem_image.mpr ⟨(k,1),mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hka,hc⟩,h1⟩,mul_one k⟩
    have hb := divisor_budget hg hnow hkn hkA hka
    obtain ⟨u,v,hu,hv,huv⟩ := Nat.dvd_mul.mp (he ▸ hkn : k ∣ a*e)
    have hv' : v ∣ k := huv ▸ dvd_mul_left _ _
    have hk0 := ne_zero_of_dvd_ne_zero hg.nz hkn
    have hsub := Nat.primeFactors_mono hv' hk0
    have ht := products_mem (hsub.trans (Nat.primeFactors_mono hkn hg.nz))
      ((card_le_card hsub).trans hb)
    rw [Nat.prod_primeFactors_of_squarefree (hsq.squarefree_of_dvd hv)] at ht
    exact mem_image.mpr ⟨(u,v),mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hu,hc⟩,ht⟩,huv⟩
  have h1 := (card_le_card hs).trans card_image_le
  rw [card_product] at h1
  have h2 := h1.trans (Nat.mul_le_mul_left _ (products_card n.primeFactors P.s))
  have hf : F A n = ((n.divisors.filter (· ∈ A)).card:ℤ) := by simp [F,wt]
  rw [hf,Int.cast_natCast]
  refine (Nat.cast_le.mpr h2).trans ?_
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  have h3 : (n.primeFactors.card:ℝ) ≤ P.U :=
    le_trans (Nat.cast_le.mpr (List.toFinset_card_le _)) hg.budget
  exact mul_le_mul ((Sieve.tau_le_self a).trans (by exact_mod_cast ha))
    (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) (by positivity)
end
end E257
namespace E257.CRT
open Finset Real
open scoped Classical
noncomputable section
variable {v W r r' y : ℕ} {x z : ℤ} {Z : ℝ}

def Pin (W r v r' : ℕ) (z : ℤ) : Prop :=
  r' ≡ r [MOD W] ∧ (r':ℤ) ≡ (v:ℤ)-z [ZMOD ((v:ℕ):ℤ)]

theorem pin_exists (h : W.Coprime v) (hv : 0 < v) (r : ℕ) (z : ℤ) :
    ∃ r', Pin W r v r' z :=
  two_classes h hv r (v-z)

theorem rough_coprime (h : Sieve.rough Z v) {n : ℕ} (hn : 0 < n) (hs : (n:ℝ) ≤ Z) :
    v.Coprime n := by
  apply Nat.coprime_of_dvd
  intro p hp hd hpn
  exact (h p hp hd).not_ge ((Nat.cast_le.mpr (Nat.le_of_dvd hn hpn)).trans hs)

theorem Pin.previous (h : Pin W r v r' z) (hy : At r' (W*v) y x) : At r W y x :=
  (hy.of_dvd (dvd_mul_right _ _)).change h.1 (Int.ModEq.refl _)

theorem Pin.signal (h : Pin W r v r' z) (hy : At r' (W*v) y z) :
    Nat.gcd y (v) = v := by
  have h1 := hy.of_dvd (dvd_mul_left (v) W)
  have h2 := Int.ModEq.trans h1 (h.2.add (Int.ModEq.refl z))
  rw [sub_add_cancel] at h2
  rw [(Int.natCast_modEq_iff.mp h2).gcd_eq]
  exact Nat.gcd_self _

theorem Pin.other (h : Pin W r v r' z) (hy : At r' (W*v) y x)
    (hr : Sieve.rough Z v) (hne : x ≠ z) (hs : ((x-z).natAbs:ℝ) ≤ Z) :
    Nat.gcd y (v) = 1 := by
  have h1 := hy.of_dvd (dvd_mul_left (v) W)
  have h2 := Int.ModEq.trans h1 (h.2.add (Int.ModEq.refl x))
  have h3 := Int.modEq_iff_dvd.mp h2.symm
  have h4 : (v:ℤ) ∣ (y:ℤ)-(x-z) := by
    convert dvd_add h3 (dvd_refl (v:ℤ)) using 1; ring
  have hc := rough_coprime hr (Int.natAbs_pos.mpr (sub_ne_zero.mpr hne)) hs
  have h6 := Stage.shifted_coprime h4 hc
  rw [sub_add_cancel,Int.natAbs_natCast] at h6
  exact h6.symm
end
end E257.CRT

namespace E257.Box
open Finset Real CRT
open scoped Classical
noncomputable section
variable {K H s R a v r' y j : ℕ} {β : ℝ} {P : Scale}

def inserted (u : Tables K H s R a β) (c i : u.t.Idx) (j v : ℕ) :=
  if i = c ∧ j = K+1 then v else 1

theorem Tables.difference (u : Tables K H s R a β) (c i : u.t.Idx)
    (hj : 1 ≤ j) (hj' : j ≤ H) :
    ((u.t.h i j-u.t.h c (K+1)).natAbs:ℝ) ≤ 2*exp (3*(H:ℝ)^14) := by
  have h1 := Nat.cast_le (α:=ℝ) |>.mpr (Int.natAbs_sub_le (u.t.h i j) (u.t.h c (K+1)))
  rw [Nat.cast_add] at h1
  linarith [u.shifts i j hj hj',u.shifts c (K+1) (by omega) u.room]

theorem Tables.gcd_pin (u : Tables K H s R a β) (c i : u.t.Idx)
    (hp : Pin u.t.W u.t.r v r' (u.t.h c (K+1)))
    (hr : freePart P v) (hs : 2*exp (3*(H:ℝ)^14) ≤ P.Z)
    (hj : 1 ≤ j) (hj' : j ≤ H) (hy : At r' (u.t.W*v) y (u.t.h i j)) :
    Nat.gcd y (v) = inserted u c i j v := by
  unfold inserted
  split
  · rename_i h
    obtain ⟨rfl,rfl⟩ := h
    rw [hp.signal hy]
  · rename_i h
    have hne : u.t.h i j ≠ u.t.h c (K+1) := by
      intro he
      obtain ⟨h1,h2⟩ := u.t.unique _ _ _ _ le_rfl u.room hj hj' he.symm
      exact h ⟨h1.symm,h2.symm⟩
    rw [hp.other hy (fun p hp hd => (hr.2 p hp hd).1) hne ((u.difference c i hj hj').trans hs)]
end
end E257.Box
namespace E257
open Finset Real CRT Box
open scoped Classical
noncomputable section

structure Grid (A : Set ℕ) (P : Scale) (K H R t₀ t : ℕ) (β : ℝ) where
  a : ℕ
  v : ℕ
  tab : Tables K H P.s R a β
  seed : Pool.Seed A P R t₀ t a v
  M : ℕ
  nle : Fintype.card tab.t.Idx ≤ M
  height : M ≤ H
  fence : Finset ℕ
  base : P.banned ⊆ fence
  guard : v.primeFactors ⊆ fence
  large : 2*exp (3*(H:ℝ)^14) ≤ P.Z
  tiny : exp ((H:ℝ)^14) ≤ P.X^(1/P.U^2)

namespace Grid
variable {A : Set ℕ} {P : Scale} {K H R t₀ t j y : ℕ} {β : ℝ}
variable (g : Grid A P K H R t₀ t β)
abbrev N := Fintype.card g.tab.t.Idx
abbrev I := Fin g.N
def idx := (Fintype.equivFin g.tab.t.Idx).symm
def D (i : g.I) := speed (g.tab.t.lab (g.idx i)) P.s
def h (i : g.I) := g.tab.t.h (g.idx i)
def lab (i : g.I) := g.tab.t.lab (g.idx i)
def W := g.tab.t.W * g.v
def inserted (c i : g.I) (j : ℕ) := Box.inserted g.tab (g.idx c) (g.idx i) j g.v

theorem npos : 0 < g.N := g.tab.t.pos
theorem mpos : 0 < g.M := g.npos.trans_le g.nle
theorem modpos : 0 < g.W := Nat.mul_pos g.tab.t.modpos g.seed.nz
theorem track (i : g.I) :
    Track K H P.s g.tab.t.W g.tab.t.r (fun j => Nat.gcd (g.tab.r₀+j) g.tab.W₀) (g.lab i) (g.h i) :=
  g.tab.t.track _
theorem dvd (i : g.I) : g.D i ∣ g.tab.t.W := (g.track i).speed_dvd
theorem dpos (i : g.I) : 0 < g.D i := Nat.pos_of_dvd_of_pos (g.dvd i) g.tab.t.modpos
theorem dle (i : g.I) : g.D i ≤ g.tab.t.W := Nat.le_of_dvd g.tab.t.modpos (g.dvd i)
theorem shift (i : g.I) (j : ℕ) : g.h i j = g.h i 0 + (g.D i:ℤ)*j := (g.track i).affine _
theorem WZ : (g.tab.t.W:ℝ) ≤ P.Z := by
  have h1 := exp_le_exp.mpr (show (H:ℝ)^14 ≤ 3*(H:ℝ)^14 by
    linarith [show 0 ≤ (H:ℝ)^14 by positivity])
  exact g.tab.modsize.trans (h1.trans
    ((le_mul_of_one_le_left (exp_pos _).le (by norm_num : (1:ℝ) ≤ 2)).trans g.large))
theorem cop : Nat.Coprime g.tab.t.W g.v :=
  (rough_coprime (fun p hp hd => (g.seed.free.2 p hp hd).1) g.tab.t.modpos g.WZ).symm
theorem labels (i : g.I) : Labels P (g.lab i) := by
  refine ⟨(g.track i).independent,fun l hl p _ hd => ?_⟩
  have h1 := (hd.trans (lab_dvd hl (g.lab i))).trans (g.dvd i)
  exact (Nat.cast_le.mpr (Nat.le_of_dvd g.tab.t.modpos h1)).trans g.WZ

theorem pin_class (c : g.I) :
    ∃ r, Pin g.tab.t.W g.tab.t.r g.v r (g.h c (K+1)) :=
  pin_exists g.cop g.seed.nz _ _
def r (c : g.I) := (g.pin_class c).choose
theorem pin (c : g.I) : Pin g.tab.t.W g.tab.t.r g.v (g.r c) (g.h c (K+1)) :=
  (g.pin_class c).choose_spec

def core (i : g.I) (j : ℕ) :=
  Nat.gcd (At.exists g.tab.t.modpos g.tab.t.r (g.h i j)).choose g.tab.t.W

theorem core_eq {c i : g.I} (hy : At (g.r c) g.W y (g.h i j)) :
    Nat.gcd y g.tab.t.W = g.core i j :=
  ((g.pin c).previous hy).same (At.exists g.tab.t.modpos g.tab.t.r (g.h i j)).choose_spec

theorem core_base {c i : g.I} (hy : At (g.r c) g.W y (g.h i j)) :
    Nat.gcd y g.tab.W₀ = Nat.gcd (g.tab.r₀+j) g.tab.W₀ := by
  have h1 := g.tab.t.prev (g.idx i) j y ((g.pin c).previous hy)
  exact h1.same (by unfold At; rw [Nat.cast_add])

theorem factors {c i : g.I} (hy : At (g.r c) g.W y (g.h i j))
    (hj : 1 ≤ j) (hj' : j ≤ H) :
    Spare g.tab.t.W (Nat.gcd y g.tab.t.W) ∧ Nat.gcd y g.W = g.core i j*g.inserted c i j ∧
    ∃ q : ℕ, g.core i j = g.D i*q ∧ q.Coprime (g.D i) ∧
      (K+1 ≤ j → q = Nat.gcd (g.tab.r₀+j) g.tab.W₀) := by
  obtain ⟨h1,hq⟩ := (g.track i).exactGcd j hj hj' _ ((g.pin c).previous hy)
  have h2 := g.tab.gcd_pin (g.idx c) (g.idx i) (g.pin c) g.seed.free g.large hj hj' hy
  have h4 := g.core_eq hy
  rw [h4] at hq
  rw [W,g.cop.gcd_mul]
  exact ⟨h1,
    congrArg₂ (· * ·) h4 h2,hq⟩

theorem ins_diag (c : g.I) : g.inserted c c (K+1) = g.v := by
  simp [inserted,Box.inserted]
theorem ins_off (c i : g.I) (ho : i ≠ c ∨ j ≠ K+1) : g.inserted c i j = 1 := by
  unfold inserted Box.inserted
  exact ite_eq_right (fun h => ho.elim (fun h1 => h1 (g.idx.injective h.1)) (fun h1 => h1 h.2))

theorem ins_dvd (c i : g.I) (j : ℕ) : g.inserted c i j ∣ g.v := by
  unfold inserted Box.inserted
  split <;> simp
end Grid
end
end E257
namespace E257
open Finset Real CRT Box
open scoped Classical
noncomputable section
variable {A : Set ℕ} {P : Scale} {K H R t₀ t j y : ℕ} {β : ℝ}

def factorCost (s N t₀ t : ℕ) := 800000*s*N^2 + 2*(t₀*t)
def initialCost (R K : ℕ) := (linear R (K+1) (K+1))^2

namespace Grid
variable (g : Grid A P K H R t₀ t β) {i c : g.I}

theorem decomposition (hy : At (g.r c) g.W y (g.h i j)) :
    ∃ u v : ℕ, Nat.gcd y g.W = u*v ∧ 0 < u ∧ 0 < v ∧
      u ≤ (linear R (K+1) j)^2 ∧ Ω v ≤ factorCost P.s g.N t₀ t := by
  obtain ⟨Y,hY,hco,hb⟩ := g.tab.t.growth
  have hv := g.seed.nz
  have hYp : 0 < Y := Nat.pos_of_dvd_of_pos (hY ▸ dvd_mul_left _ _) g.tab.t.modpos
  have u0 := Nat.gcd_pos_of_pos_right y (Nat.zero_lt_of_lt g.tab.positive)
  have v0 := Nat.gcd_pos_of_pos_right y hYp
  have w0 := Nat.gcd_pos_of_pos_right y hv
  refine ⟨Nat.gcd y g.tab.W₀,Nat.gcd y Y * Nat.gcd y g.v,?_,u0,
    Nat.mul_pos v0 w0,?_,?_⟩
  · rw [W,g.cop.gcd_mul,hY,hco.gcd_mul,mul_assoc]
  · rw [g.core_base hy]
    exact g.tab.init.growth j
  · rw [Ω_mul v0 w0]
    refine Nat.add_le_add ((Ω_mono (Nat.gcd_dvd_right _ _) hYp).trans hb) ?_
    refine (Ω_mono (Nat.gcd_dvd_right _ _) hv).trans ?_
    exact g.seed.budget.trans (by omega)

theorem gcd_length (hy : At (g.r c) g.W y (g.h i j)) (hj : j ≤ K+1) :
    Ω (Nat.gcd y g.W) ≤ initialCost R K + factorCost P.s g.N t₀ t := by
  obtain ⟨u,v,he,hp,hv,hu,hb⟩ := g.decomposition hy
  rw [he,Ω_mul hp hv]
  refine Nat.add_le_add ((Nat.lt_two_pow_self.le.trans (pow_Ω hp)).trans (hu.trans ?_)) hb
  unfold initialCost linear
  gcongr

theorem gcd_tau (hy : At (g.r c) g.W y (g.h i j)) :
    Sieve.tau (Nat.gcd y g.W) ≤ (linear R (K+1) j:ℝ)^2 * 2^factorCost P.s g.N t₀ t := by
  obtain ⟨u,v,he,hp,hv,hu,hb⟩ := g.decomposition hy
  rw [he]
  refine (Sieve.tau_mul _ _).trans ?_
  exact mul_le_mul ((Sieve.tau_le_self _).trans (by exact_mod_cast hu))
    ((tau_pow hv).trans (pow_le_pow_right₀ (by norm_num) hb))
    (by unfold Sieve.tau; positivity) (by positivity)

def rem (g : Grid A P K H R t₀ t β) (y : ℕ) := y / Nat.gcd y g.W

theorem gcd_rem (g : Grid A P K H R t₀ t β) (y : ℕ) :
    y = Nat.gcd y g.W * g.rem y := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm

theorem rem_cop (hy : At (g.r c) g.W y (g.h i j)) (hj : 1 ≤ j) (hj' : j ≤ H) :
    (g.rem y).Coprime g.tab.t.W := by
  apply ((g.factors hy hj hj').1.coprime g.tab.t.modpos).of_dvd_left
  apply Nat.dvd_div_of_mul_dvd
  exact (Nat.mul_dvd_mul (Nat.dvd_gcd (Nat.gcd_dvd_left _ _) ((Nat.gcd_dvd_right y g.tab.t.W).trans (dvd_mul_right _ g.v))) (dvd_refl (g.rem y))).trans
    (dvd_of_eq (g.gcd_rem y).symm)

theorem big_part {c i : g.I} {j : ℕ}
    (hf : freePart P (g.rem y)) (hc : Sieve.clean g.fence (g.rem y)) :
    freePart P (g.inserted c i j*g.rem y) := by
  have hi := g.ins_dvd c i j
  have h1 : freePart P (g.inserted c i j) :=
    ⟨g.seed.free.1.squarefree_of_dvd hi,fun p hp hd => g.seed.free.2 p hp (hd.trans hi)⟩
  refine Pool.free_mul h1 hf (Nat.coprime_of_dvd ?_)
  intro p hp hd hd'
  exact hc.2 p hp hd' (g.guard (Nat.mem_primeFactors.mpr ⟨hp,hd.trans hi,g.seed.nz.ne'⟩))

theorem good (hy : At (g.r c) g.W y (g.h i j)) (hj : 1 ≤ j) (hj' : j ≤ K+1)
    (hp : 0 < y) (hs : (y:ℝ) ≤ 3*P.X) (hb : (Ω y:ℝ) ≤ P.U) (hf : freePart P (g.rem y))
    (hc : Sieve.clean g.fence (g.rem y)) :
    Good P y (g.core i j) := by
  have hjH := hj'.trans g.tab.room
  refine ⟨hp.ne',hs,hb,?_,_,?_,g.big_part (c:=c) (i:=i) (j:=j) hf hc⟩
  · have hd := Nat.le_of_dvd g.tab.t.modpos (Nat.gcd_dvd_right y g.tab.t.W)
    rw [g.core_eq hy] at hd
    exact (Nat.cast_le.mpr hd).trans (g.tab.modsize.trans g.tiny)
  · have hh := g.gcd_rem y
    rw [(g.factors hy hj hjH).2.1,mul_assoc] at hh
    exact hh

theorem value_late (hy : At (g.r c) g.W y (g.h i j)) (hj : K+1 ≤ j) (hj' : j ≤ H)
    {n : ℕ} (he : y = g.D i*n) :
    n = Nat.gcd (g.tab.r₀+j) g.tab.W₀ * (g.inserted c i j*g.rem y) := by
  obtain ⟨_,h1,q,hq,_,hq'⟩ := g.factors hy (by omega) hj'
  have h2 := g.gcd_rem y
  rw [h1,hq,hq' hj,mul_assoc,mul_assoc] at h2
  exact Nat.eq_of_mul_eq_mul_left (g.dpos i) (he.symm.trans h2)
end Grid
end
end E257
namespace E257.Grid
open Finset Box
open scoped Classical
noncomputable section
variable {A : Set ℕ} {P : Scale} {K H R t₀ t j l : ℕ} {β : ℝ}
variable (g : Grid A P K H R t₀ t β)

def rankCount := g.N / (K+1)^8
def sig (j l : ℕ) (i : g.I) := signature (g.lab i) l (g.h i (j+1))

theorem sig_count (hj : j < K) (hl : l < P.s) :
    (univ.image (g.sig j l)).card ≤ g.rankCount := by
  have h1 := g.tab.t.few l hl (j+1) (by omega) hj
  have hs : univ.image (g.sig j l) ⊆ univ.image (fun i =>
      signature (g.tab.t.lab i) l (g.tab.t.h i (j+1))) := by
    apply image_subset_iff.mpr
    exact fun i _ => mem_image.mpr ⟨g.idx i,mem_univ _,rfl⟩
  apply (Nat.le_div_iff_mul_le (by positivity)).mpr
  rw [mul_comm]
  exact (Nat.mul_le_mul_left _ (card_le_card hs)).trans h1

theorem rank_pos (hs : 0 < P.s) : 0 < g.rankCount := by
  let i : g.I := ⟨0,g.npos⟩
  have hK := g.tab.big
  exact (card_pos.mpr ⟨g.sig 0 0 i,mem_image_of_mem _ (mem_univ _)⟩).trans_le
    (g.sig_count (by omega) hs)

theorem rank_budget (hs : 0 < P.s) : 2*(1+K*P.s*g.rankCount) ≤ g.N := by
  have hK := g.tab.big
  have h1 : P.s ≤ K := by
    have h2 := Real.log_le_self (by positivity : (0:ℝ) ≤ K)
    exact Nat.cast_le.mp (by linarith [g.tab.length] : (P.s:ℝ) ≤ K)
  have h3 : (K+1)^3 ≤ (K+1)^8 := Nat.pow_le_pow_right (by omega) (by decide)
  have h4 : 2+2*K*P.s ≤ (K+1)^3 := by
    nlinarith [Nat.mul_le_mul_left K h1,show 0 ≤ K^3 by positivity]
  have h5 := Nat.mul_le_mul_right g.rankCount (h4.trans h3)
  have h6 : (K+1)^8 * g.rankCount ≤ g.N := Nat.mul_div_le _ _
  linarith [h5.trans h6,g.rank_pos hs]

theorem encoder (hs : 0 < P.s) :
    ∃ code : ℕ → ℕ → g.I → Fin g.rankCount,
      ∀ j < K, ∀ l < P.s, ∀ i i', code j l i = code j l i' →
        g.h i (j+1) = g.h i' (j+1) ∧ ∀ u ≠ l, g.lab i u = g.lab i' u := by
  have aux (j l : ℕ) : ∃ f : g.I → Fin g.rankCount, j < K → l < P.s →
      ∀ i i', f i = f i' → g.sig j l i = g.sig j l i' := by
    by_cases h : j < K ∧ l < P.s
    · let S := univ.image (g.sig j l)
      let p (i : g.I) : ↥S := ⟨g.sig j l i,mem_image_of_mem _ (mem_univ _)⟩
      have hn : Fintype.card ↥S ≤ g.rankCount := by
        rw [Fintype.card_coe]; exact g.sig_count h.1 h.2
      let e := Fintype.equivFin ↥S
      exact ⟨fun i => Fin.castLE hn (e (p i)),fun _ _ _ _ he =>
        congrArg Subtype.val (e.injective (Fin.castLE_injective hn he))⟩
    exact ⟨fun _ => ⟨0,g.rank_pos hs⟩,fun hj hl => (h ⟨hj,hl⟩).elim⟩
  choose code hc using aux
  refine ⟨code,fun j hj l hl i i' he => ?_⟩
  have h := hc j l hj hl i i' he
  refine ⟨congrArg Prod.snd h,fun u hu => ?_⟩
  have h1 := congrFun (congrArg Prod.fst h) u
  simpa only [sig,signature,patch,ite_eq_right hu] using h1

theorem lab_pos (i : g.I) (hl : l < P.s) : 0 < g.lab i l :=
  Nat.pos_of_dvd_of_pos (lab_dvd hl (g.lab i)) (g.dpos i)

theorem prefix_pos (i : g.I) (hl : l ≤ P.s) : 0 < speed (g.lab i) l :=
  prod_pos fun _ hi => g.lab_pos i ((mem_range.mp hi).trans_le hl)

theorem same_prefix (i i' : g.I) (hl : l < P.s) (hlabs : ∀ u ≠ l, g.lab i u = g.lab i' u)
    {m m' : ℕ} (he : g.D i * m = g.D i' * m') :
    speed (g.lab i) (l+1) * m = speed (g.lab i') (l+1) * m' := by
  let E := Ico (l+1) P.s
  have h1 : (∏ u ∈ E, g.lab i u) = ∏ u ∈ E, g.lab i' u :=
    prod_congr rfl fun u hu => hlabs u (by have := (mem_Ico.mp hu).1; omega)
  have h2 : 0 < ∏ u ∈ E, g.lab i' u := prod_pos fun _ hu => g.lab_pos _ (mem_Ico.mp hu).2
  apply Nat.eq_of_mul_eq_mul_right h2
  rw [mul_right_comm _ m,mul_right_comm _ m']
  change (∏ u ∈ range (l+1), g.lab i u)*(∏ u ∈ E, g.lab i' u)*m = _
  conv_lhs => rw [← h1]
  unfold E speed
  rw [prod_range_mul_prod_Ico _ hl,prod_range_mul_prod_Ico _ hl]
  exact he
end
end E257.Grid
namespace E257.Grid
open Finset Real Sieve
open scoped Classical
noncomputable section
variable {A : Set ℕ} {P : Scale} {b K H R t₀ t δ : ℕ} {β : ℝ}
variable {g : Grid A P K H R t₀ t β}

theorem size_bound (hb : 2 ≤ b) (hs : 0 < P.s) (g : Grid A P K H R t₀ t β) :
    exp ((K:ℝ)/8) ^ g.N < (b:ℝ) ^ (K * (g.N - (1+K*P.s*g.rankCount))) := by
  have h1 : (2:ℝ) ≤ b := by exact_mod_cast hb
  have h2 := exp_half_le_two.trans h1
  refine lt_of_lt_of_le ?_ (pow_le_pow_left₀ (exp_pos _).le h2 _)
  rw [← exp_nat_mul,← exp_nat_mul,exp_lt_exp]
  have he : (g.N:ℝ) ≤ 2*(↑(g.N - (1+K*P.s*g.rankCount)):ℝ) := by
    exact_mod_cast (by have := g.rank_budget hs; omega :
      g.N ≤ 2*(g.N - (1+K*P.s*g.rankCount)))
  rw [Nat.cast_mul]
  have hk : (0:ℝ) < K := by exact_mod_cast (by have := g.tab.big; omega : 0 < K)
  have hn : (0:ℝ) < g.N := by exact_mod_cast g.npos
  linarith [mul_le_mul_of_nonneg_left he hk.le,mul_pos hk hn]

end
end E257.Grid
