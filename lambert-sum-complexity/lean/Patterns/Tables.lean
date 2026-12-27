module

public import Patterns.Witness
public import Patterns.Shift

@[expose] public section

/- Adapted from C. M. Hong (26 December 2026), Erdős Problem 257,
   Growing Prime-Factor Bounds with a Small Radix. Lean certificate,
   https://doi.org/10.5281/zenodo.25645461 (CC BY 4.0).
   Ported from Lean 4.29 to 4.36 and regrouped by topic. -/

/- Omega257 -/
namespace E257
open Finset
open scoped Classical
noncomputable section
def Ω (n : ℕ) := n.primeFactorsList.length

theorem Ω_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : Ω (a*b) = Ω a + Ω b := by
  simpa only [Ω,List.length_append] using (Nat.perm_primeFactorsList_mul ha.ne' hb.ne').length_eq

theorem Ω_mono {a b : ℕ} (h : a ∣ b) (hb : 0 < b) : Ω a ≤ Ω b :=
  (Nat.primeFactorsList_sublist_of_dvd h hb.ne').length_le

@[simp] theorem Ω_one : Ω 1 = 0 := by simp [Ω]

theorem Ω_prod {ι : Type*} (s : Finset ι) {f : ι → ℕ} (hp : ∀ i, 0 < f i) :
    Ω (∏ i ∈ s, f i) = ∑ i ∈ s, Ω (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [prod_insert hi,sum_insert hi,Ω_mul (hp i) (prod_pos fun j _ => hp j),ih]

theorem Ω_square {n : ℕ} (hn : 0 < n) : Ω (n^2) = 2 * Ω n := by
  rw [sq,Ω_mul hn hn,two_mul]

theorem pow_Ω {n : ℕ} (hn : 0 < n) : 2^Ω n ≤ n := by
  have h : ∀ l : List ℕ, (∀ p ∈ l, Nat.Prime p) → 2^l.length ≤ l.prod := by
    intro l
    induction l with
    | nil => simp
    | cons p l ih =>
      intro hp
      rw [List.length_cons,List.prod_cons,pow_succ']
      exact Nat.mul_le_mul (hp p (by simp)).two_le (ih fun q hq => hp q (by simp [hq]))
  simpa only [Ω,Nat.prod_primeFactorsList hn.ne'] using h n.primeFactorsList
    (fun _ hp => Nat.prime_of_mem_primeFactorsList hp)

theorem tau_pow {n : ℕ} (hn : 0 < n) : Sieve.tau n ≤ (2:ℝ)^Ω n := by
  have hl (l : List ℕ) (hp : ∀ p ∈ l, Nat.Prime p) : Sieve.tau l.prod ≤ (2:ℝ)^l.length := by
    induction l with
    | nil => simp [Sieve.tau]
    | cons p l ih =>
      have h1 : Sieve.tau p = 2 := by
        have h2 := hp p (by simp)
        simp [Sieve.tau,h2.divisors,h2.ne_one.symm]
      rw [List.length_cons,pow_succ',List.prod_cons]
      apply (Sieve.tau_mul _ _).trans
      rw [h1]
      exact mul_le_mul_of_nonneg_left (ih fun q hq => hp q (by simp [hq])) (by norm_num)
  simpa only [Ω,Nat.prod_primeFactorsList hn.ne'] using hl n.primeFactorsList
    (fun _ hp => Nat.prime_of_mem_primeFactorsList hp)

namespace Box
variable {S : Finset ℕ} {K H m B R Λ k A s Δ C : ℕ}
theorem Selected.omega_added (h : Selected S K H m R A B Λ s k Δ C) :
    Ω (added S K m B Δ C) ≤ 800000 * number S K m ^ 2 := by
  rw [added,Ω_prod (f:=@factor S K m B Δ C) _ (fun i => pow_pos (h.slope_pos i) 2)]
  refine (sum_le_card_nsmul _ _ (800000 * number S K m) ?_).trans ?_
  · intro w _
    rw [factor,Ω_square (h.slope_pos _)]
    have h1 : Ω (slope B Δ C w) ≤ 400000 * number S K m := h.bank.length w
    omega
  · rw [card_univ,smul_eq_mul,number]
    exact le_of_eq (by ring)
end Box
end
end E257

/- Fiber257 -/
namespace E257.Box
open Finset
open scoped Classical
noncomputable section
variable {ρ : Type*} [Fintype ρ] {S : Finset ℕ} {K H m B R Λ k A s Δ C : ℕ}

def patch (a : ℕ → ℕ) (k d l : ℕ) := if l = k then d else a l
def signature (a : ℕ → ℕ) (l : ℕ) (x : ℤ) := (patch a l 1,x)

def Few (K k : ℕ) (a : ρ → ℕ → ℕ) (h : ρ → ℕ → ℤ) :=
  ∀ l < k, ∀ j, 1 ≤ j → j ≤ K →
    (K+1)^8 * (univ.image (fun i => signature (a i) l (h i j))).card ≤ Fintype.card ρ

def newLab (a : ρ → ℕ → ℕ) (k B Δ C : ℕ) (i : ρ × Pick S K m) :=
  patch (a i.1) k (slope B Δ C i.2)
def newShift (h : ρ → ℕ → ℤ) (B Δ C : ℕ) (i : ρ × Pick S K m) (j : ℕ) :=
  shift B Δ C i.2 (h i.1 j)

theorem patch_comm (a : ℕ → ℕ) {l k : ℕ} (hne : l ≠ k) (b d : ℕ) :
    patch (patch a k b) l d = patch (patch a l d) k b := by
  funext i
  unfold patch
  split_ifs <;> first | rfl | omega

theorem Selected.few (sel : Selected S K H m R A B Λ s k Δ C)
    {a : ρ → ℕ → ℕ} {h : ρ → ℕ → ℤ}
    (hf : Few K k a h) (hr : ∀ i, Ready S K B R (h i)) :
    Few K (k+1) (ρ:=ρ × Pick S K m) (newLab a k B Δ C) (newShift h B Δ C) := by
  intro l hl j hj hj'
  let I := univ.image fun i : ρ × Pick S K m =>
    signature (newLab a k B Δ C i) l (newShift h B Δ C i j)
  change (K+1)^8 * I.card ≤ _
  rw [Fintype.card_prod]
  rcases Nat.lt_succ_iff_lt_or_eq.mp hl with hl|rfl
  · let E := univ.image (fun i => signature (a i) l (h i j))
    let f (u : ((ℕ → ℕ) × ℤ) × Pick S K m) :=
      (patch u.1.1 k (slope B Δ C u.2),shift B Δ C u.2 u.1.2)
    have hs : I ⊆ (E ×ˢ univ).image f := by
      apply image_subset_iff.mpr
      rintro ⟨i,w⟩ _
      refine mem_image.mpr ⟨(signature (a i) l (h i j),w),
        mem_product.mpr ⟨mem_image_of_mem _ (mem_univ i),mem_univ _⟩,?_⟩
      unfold f signature newLab newShift
      dsimp only
      rw [patch_comm _ hl.ne]
    have h1 := (card_le_card hs).trans card_image_le
    rw [card_product,card_univ] at h1
    refine (Nat.mul_le_mul_left _ h1).trans ?_
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (hf l hl j hj hj')
  · let E (i : ρ) := univ.image (fun w : Pick S K m => shift B Δ C w (h i j))
    let f (i : ρ) (x : ℤ) := signature (a i) l x
    have hs : I ⊆ univ.biUnion (fun i => (E i).image (f i)) := by
      apply image_subset_iff.mpr
      rintro ⟨i,w⟩ _
      refine mem_biUnion.mpr ⟨i,mem_univ _,mem_image.mpr ⟨shift B Δ C w (h i j),
        mem_image_of_mem _ (mem_univ w),?_⟩⟩
      unfold f signature newLab newShift
      dsimp only
      congr 1
      funext x
      by_cases hx : x = l <;> simp [patch,hx]
    have h1 := (card_le_card hs).trans card_biUnion_le
    refine (Nat.mul_le_mul_left _ h1).trans ?_
    rw [mul_sum]
    have h2 (i : ρ) (_ : i ∈ univ) : (K+1)^8 * ((E i).image (f i)).card ≤ number S K m :=
      (Nat.mul_le_mul_left _ card_image_le).trans (sel.early (hr i) hj hj')
    exact (sum_le_sum h2).trans (by rw [sum_const,card_univ,smul_eq_mul]; exact le_rfl)
end
end E257.Box

/- BaseProduct257 -/
namespace E257.CRT
open Finset
open scoped Classical
noncomputable section
variable {a L H R : ℕ}

def group (a L : ℕ) := (Icc 1 L).filter fun p => Nat.Prime p ∧ ¬p ∣ a+1
def base (a L : ℕ) := a * (∏ p ∈ group a L, p)
def depth (R H : ℕ) := (R+2)*(H+H+1)+1
def initial (a L R H : ℕ) := (base a L)^(depth R H) * (a+1)^(depth R H)

theorem base_pos (ha : 0 < a) (L : ℕ) : 0 < base a L :=
  Nat.mul_pos ha (prod_pos fun _ hp => (mem_filter.mp hp).2.1.pos)

theorem base_cop (a L : ℕ) : Nat.Coprime (base a L) (a+1) := by
  apply Nat.Coprime.mul_left
  · rw [Nat.coprime_self_add_right]; exact Nat.coprime_one_right _
  · apply Nat.Coprime.prod_left
    intro p hp
    obtain ⟨_,hp,hd⟩ := mem_filter.mp hp
    exact hp.coprime_iff_not_dvd.mpr hd

theorem base_all (a L R H p : ℕ) (hp : Nat.Prime p) (h : p ≤ L) : p ∣ initial a L R H := by
  have hd : depth R H ≠ 0 := by unfold depth; omega
  by_cases h1 : p ∣ a+1
  · exact ((h1.trans (dvd_pow_self _ hd))).trans (dvd_mul_left _ _)
  have hg : p ∈ group a L := mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.pos,h⟩,hp,h1⟩
  have hb : p ∣ base a L := (dvd_prod_of_mem (fun x : ℕ => x) hg).trans (dvd_mul_left _ _)
  exact (hb.trans (dvd_pow_self _ hd)).trans (dvd_mul_right _ _)

theorem base_upper (ha : a ≤ L) (R H : ℕ) :
    initial a L R H ≤ (L+1)^((L+2)*depth R H) := by
  have h1 : (∏ p ∈ group a L, p) ≤ (L+1)^L := by
    calc
      _ ≤ ∏ _p ∈ group a L, (L+1) := Finset.prod_le_prod (fun p hp =>
        ((mem_Icc.mp (mem_filter.mp hp).1).2.trans (Nat.le_succ L)))
      _ ≤ _ := by
        rw [prod_const]
        refine Nat.pow_le_pow_right (by omega) ?_
        simpa only [group,Nat.card_Icc,Nat.add_sub_cancel] using
          (card_filter_le (Icc 1 L) (fun p => Nat.Prime p ∧ ¬p ∣ a+1))
  rw [initial,← mul_pow,pow_mul]
  apply Nat.pow_le_pow_left
  rw [pow_succ,pow_succ']
  exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) h1) (by omega)

theorem base_lower (ha : 0 < a) (L R H : ℕ) :
    H < initial a L R H := by
  have h1 : H ≤ depth R H := by unfold depth; nlinarith
  have h2 := Nat.pow_le_pow_left (show 2 ≤ a+1 by omega) (depth R H)
  exact (h1.trans_lt Nat.lt_two_pow_self).trans_le (h2.trans
    (Nat.le_mul_of_pos_left _ (pow_pos (base_pos ha _) _)))

theorem base_dvd (a L R H : ℕ) : a ∣ (base a L)^(depth R H) :=
  (dvd_mul_right a _).trans (dvd_pow_self _ (by unfold depth; omega))
end
end E257.CRT

/- BaseClass257 -/
namespace E257.CRT
open Finset
noncomputable section
variable {a L H R k n : ℕ}

def linear (R k j : ℕ) := (R+2)*(k+j+1)

structure First (a R k H W n : ℕ) : Prop where
  signal : Nat.gcd (n+k) W = a
  early : ∀ j ≤ H, Spare W (Nat.gcd (n+j) W)
  growth : ∀ j, Nat.gcd (n+j) W ≤ (linear R k j)^2

theorem first_of_congruences (ha : 0 < a) (har : a ≤ R) (hk : k ≤ H)
    (h1 : (a+1)*(n+k) ≡ a [MOD (base a L)^(depth R H)])
    (h2 : (a+2)*(n+k) ≡ a [MOD (a+1)^(depth R H)]) :
    First a R k H (initial a L R H) n := by
  let W := (base a L)^(depth R H)
  let V := (a+1)^(depth R H)
  have hc : Nat.Coprime W V := ((base_cop a L).pow_left _).pow_right _
  have hv : Nat.Coprime (a+2) V := by
    apply Nat.Coprime.pow_right
    rw [show a+2 = (a+1)+1 from rfl,Nat.coprime_self_add_left]
    exact Nat.coprime_one_left _
  have hw : Nat.Coprime (a+1) W := (base_cop a L).symm.pow_right _
  have h1' (j : ℕ) : Nat.gcd (n+j) W ≤ linear R k j := by
    refine (gcd_control ha (by omega) h1 j).trans ?_
    unfold linear
    nlinarith
  have h2' (j : ℕ) : Nat.gcd (n+j) V ≤ linear R k j := by
    refine (gcd_control ha (by omega) h2 j).trans ?_
    unfold linear
    nlinarith
  constructor
  · have hw' : Nat.gcd (n+k) W = Nat.gcd a W :=
      (hw.gcd_mul_left_cancel _).symm.trans h1.gcd_eq
    have hv' : Nat.gcd (n+k) V = Nat.gcd a V :=
      (hv.gcd_mul_left_cancel _).symm.trans h2.gcd_eq
    change Nat.gcd (n+k) (W*V) = _
    rw [hc.gcd_mul,hw',hv',← hc.gcd_mul,Nat.gcd_eq_left ((base_dvd a L R H).trans
      (dvd_mul_right _ _))]
  · intro j hj
    have h3 : linear R k j < 2^(depth R H) := by
      refine lt_trans ?_ Nat.lt_two_pow_self
      unfold linear depth
      exact Nat.lt_succ_of_le (Nat.mul_le_mul_left _ (by omega))
    change Spare (W*V) _
    rw [show initial a L R H = W*V from rfl,hc.gcd_mul]
    exact (Spare.power (Nat.gcd_dvd_right _ _) ((h1' j).trans_lt h3) (base_pos ha L)).mul
      (Spare.power (Nat.gcd_dvd_right _ _) ((h2' j).trans_lt h3) (Nat.succ_pos a))
      (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
  · intro j
    change Nat.gcd (n+j) (W*V) ≤ _
    rw [hc.gcd_mul,sq]
    exact Nat.mul_le_mul (h1' j) (h2' j)

/-- The two groups have denominators a+1 and a+2. Each exceeds a, so both
    linear factors are nonzero at every integer depth. -/
theorem small_primes (ha : 0 < a) (har : a ≤ R) (hk : k ≤ H) (hL : a ≤ L) :
    ∃ W r : ℕ, H < W ∧ W ≤ (L+1)^((L+2)*depth R H) ∧
      (∀ p : ℕ, p.Prime → p ≤ L → p ∣ W) ∧
      ∀ n : ℕ, n ≡ r [MOD W] → First a R k H W n := by
  let W := (base a L)^(depth R H)
  let V := (a+1)^(depth R H)
  have hc : Nat.Coprime W V := ((base_cop a L).pow_left _).pow_right _
  have hv : Nat.Coprime V (a+2) := by
    apply Nat.Coprime.pow_left
    rw [show a+2 = (a+1)+1 from rfl,Nat.coprime_self_add_right]
    exact Nat.coprime_one_right _
  obtain ⟨x,hx⟩ := solve (pow_pos (base_pos ha L) (depth R H))
    ((base_cop a L).pow_left _) a k
  obtain ⟨y,hy⟩ := solve (pow_pos (Nat.succ_pos a) (depth R H)) hv a k
  obtain ⟨r,hr,hr'⟩ := Nat.chineseRemainder hc x y
  refine ⟨initial a L R H,r,base_lower ha _ _ _,base_upper hL _ _,base_all a L R H,?_⟩
  intro n hn
  have hn1 := (hn.of_dvd (dvd_mul_right W V)).trans hr
  have hn2 := (hn.of_dvd (dvd_mul_left V W)).trans hr'
  exact first_of_congruences ha har hk (((hn1.add_right _).mul_left _).trans hx)
    (((hn2.add_right _).mul_left _).trans hy)
end
end E257.CRT

/- Track257 -/
namespace E257.Box
open Finset CRT
open scoped Classical
noncomputable section

def speed (a : ℕ → ℕ) (k : ℕ) := ∏ l ∈ range k, a l

structure Track (K H k W r : ℕ) (small a : ℕ → ℕ) (h : ℕ → ℤ) : Prop where
  speed_dvd : speed a k ∣ W
  independent : ∀ l < k, ∀ i < k, l ≠ i → (a l).Coprime (a i)
  affine : ∀ j : ℕ, h j = h 0 + (speed a k:ℤ)*j
  exactGcd : ∀ j : ℕ, 1 ≤ j → j ≤ H → ∀ y : ℕ, At r W y (h j) →
    Spare W (Nat.gcd y W) ∧ ∃ q : ℕ, Nat.gcd y W = speed a k*q ∧
      q.Coprime (speed a k) ∧ (K+1 ≤ j → q = small j)

variable {S : Finset ℕ} {K H m B R Λ j k A s Δ C y r r' : ℕ} {a small : ℕ → ℕ} {f : ℕ → ℤ}

theorem speed_step (a : ℕ → ℕ) (k b : ℕ) :
    speed (patch a k b) (k+1) = speed a k * b := by
  rw [speed,prod_range_succ]
  congr 1
  · exact prod_congr rfl (fun i hi => ite_eq_right (mem_range.mp hi).ne)
  · simp [patch]

theorem lab_dvd {l : ℕ} (hl : l < k) (a : ℕ → ℕ) : a l ∣ speed a k :=
  dvd_prod_of_mem _ (mem_range.mpr hl)

theorem track_zero {b : ℕ} (h : First b R (K+1) H Δ r) :
    Track K H 0 Δ r (fun j => Nat.gcd (r+j) Δ) (fun _ => 1) (fun j => j) := by
  refine ⟨by simp [speed],by simp,by simp [speed],?_⟩
  intro j _ hj y hy
  have h0 : At r Δ (r+j) j := by unfold At; rw [Nat.cast_add]
  have h1 := hy.same h0
  rw [h1]
  exact ⟨h.early _ hj,_,by simp [speed],by simp [speed],fun _ => rfl⟩

theorem Track.next (t : Track K H k Δ r small a f)
    (sel : Selected S K H m R A B Λ s k Δ C) (hc : Classes S K m B Δ C r r')
    (hr : Ready S K B R f) (w : Pick S K m) :
    Track K H (k+1) (modulus S K m B Δ C) r' small
      (patch a k (slope B Δ C w)) (fun j => shift B Δ C w (f j)) := by
  let d := slope B Δ C w
  let V := added S K m B Δ C
  have hold : Nat.Coprime Δ V := old_cop _ _ _ _ _ _
  have hd : d ∣ V := divides_added _ _ _ w
  have hco (l) (hl : l < k) : Nat.Coprime (a l) d :=
    (hold.of_dvd_left ((lab_dvd hl a).trans t.speed_dvd)).of_dvd_right hd
  constructor
  · rw [speed_step]
    exact Nat.mul_dvd_mul t.speed_dvd hd
  · intro l hl i hi hn
    unfold patch
    split_ifs with he he' he'
    · omega
    · subst l; exact (hco i (by omega)).symm
    · subst i; exact hco l (by omega)
    · exact t.independent l (by omega) i (by omega) hn
  · intro j
    rw [speed_step]
    unfold shift
    rw [t.affine j,Nat.cast_mul]
    ring
  · intro j hj hj' y hy
    have hy' := hc.previous hy
    obtain ⟨h₁,q,hq,hcop,hq'⟩ := t.exactGcd j hj hj' y hy'
    obtain ⟨h₂,e,he,hce,hed,he'⟩ := sel.gcd_stage hc hr hj hj' hy
    have hg : q ∣ Δ := (dvd_mul_left _ _).trans (hq ▸ Nat.gcd_dvd_right y Δ)
    have h3 : Nat.Coprime q d := (hold.of_dvd_left hg).of_dvd_right hd
    have h4 : Nat.Coprime e (speed a k) := (hold.symm.of_dvd_left hed).of_dvd_right t.speed_dvd
    rw [speed_step]
    change Spare (Δ*V) (Nat.gcd y (Δ*V)) ∧ ∃ q, Nat.gcd y (Δ*V) = _ ∧ _
    rw [hold.gcd_mul]
    refine ⟨h₁.mul h₂ (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _),q*e,?_,
      (hcop.mul_right h3).mul_left (h4.mul_right hce),fun hK => ?_⟩
    · rw [hq,he]; ring
    · rw [he' hK,mul_one,hq' hK]
end
end E257.Box

/- Tower257 -/
namespace E257.Box
open Finset Real CRT
open scoped Classical
noncomputable section

/-- Scalar data for a finite iteration. k counts fully completed levels. -/
structure Plan (K H s Λ W₀ : ℕ) where
  amin : 1 < Λ
  minK : 2 ≤ K
  minH : K+1 ≤ H
  high : 8*(K+H+1) ≤ Λ
  slots : places K ≤ Λ
  M : ℕ
  pos : 0 < M
  small : ∀ p : ℕ, p.Prime → p ≤ 2*M → p ∣ W₀
  radii : ℕ → ℕ
  widths : ℕ → ℕ
  caps : ℕ → ℕ
  init : W₀ ≤ caps 0
  floor : ∀ k ≤ s, Λ ≤ caps k
  room : ∀ k ≤ s, ∀ S : Finset ℕ, Fintype.card ↥S+1 ≤ (Branch.mono 1 k).card →
    Room S K H (widths k) (radii k) Λ
  size : ∀ k < s, ∀ S : Finset ℕ, Fintype.card ↥S+1 ≤ (Branch.mono 1 k).card →
    number S K (widths k) ≤ M
  radial : ∀ k < s, ∀ d : ℕ, d+1 ≤ (Branch.mono 1 k).card →
    nextRadius K (widths k) d (radii k) ≤ radii (k+1)
  scale : ∀ k < s, ∀ n, 0 < n → n ≤ M → enlarge (caps k) s n ≤ caps (k+1)
  admiss : ∀ A ≥ Λ, ∀ n, 0 < n → n ≤ M →
    1 < log (heightAt A s n) ∧ Sieve.Room (log (heightAt A s n)) n
      (Sieve.depth (log (heightAt A s n)))

variable {K H s Λ W₀ r₀ k : ℕ}

structure Tower (K H k W₀ r₀ : ℕ) where
  Idx : Type
  [inst : Fintype Idx]
  pos : 0 < Fintype.card Idx
  W : ℕ
  r : ℕ
  lab : Idx → ℕ → ℕ
  h : Idx → ℕ → ℤ
  modpos : 0 < W
  growth : ∃ Y : ℕ, W = W₀*Y ∧ W₀.Coprime Y ∧ Ω Y ≤ 800000*k*(Fintype.card Idx)^2
  prev : ∀ i j y, At r W y (h i j) → At r₀ W₀ y j
  track : ∀ i, Track K H k W r (fun j => Nat.gcd (r₀+j) W₀) (lab i) (h i)
  unique : ∀ i i' j j', K+1 ≤ j → j ≤ H → 1 ≤ j' → j' ≤ H →
    h i j = h i' j' → i = i' ∧ j = j'
  few : Few K k lab h
attribute [instance] Tower.inst

theorem Tower.base {a R : ℕ} (h : First a R (K+1) H W₀ r₀) (hw : 0 < W₀) :
    ∃ t : Tower K H 0 W₀ r₀, t.W = W₀ ∧ Fintype.card t.Idx = 1 ∧
      ∀ i j, t.h i j = j := by
  let t : Tower K H 0 W₀ r₀ :=
    { Idx := Unit, pos := by simp, W := W₀, r := r₀, lab := fun _ _ => 1,
      h := fun _ j => j, modpos := hw
      growth := ⟨1,by simp⟩
      prev := fun _ _ _ h => h
      track := fun _ => track_zero h
      unique := fun i i' j j' _ _ _ _ he => ⟨Subsingleton.elim _ _,by exact_mod_cast he⟩
      few := by intro l hl; omega }
  exact ⟨t,rfl,by simp [t],fun _ _ => rfl⟩

theorem Tower.prev_dvd (t : Tower K H k W₀ r₀) : W₀ ∣ t.W := by
  obtain ⟨Y,hY,_⟩ := t.growth
  exact ⟨Y,hY⟩

theorem Tower.omega_step (t : Tower K H k W₀ r₀)
    {m B R A C : ℕ} {S : Finset ℕ} (sel : Selected S K H m R A B Λ s k t.W C) :
    let W := modulus S K m B t.W C
    ∃ Y : ℕ, W = W₀*Y ∧ W₀.Coprime Y ∧
      Ω Y ≤ 800000*(k+1)*(Fintype.card (t.Idx × Pick S K m))^2 := by
  obtain ⟨Y,hy,hco,hb⟩ := t.growth
  let V := added S K m B t.W C
  have hp : 0 < Y := Nat.pos_of_dvd_of_pos (hy ▸ dvd_mul_left _ _) t.modpos
  have hv : W₀.Coprime V := (old_cop S K m B t.W C).of_dvd_left t.prev_dvd
  refine ⟨Y*V,?_,hco.mul_right hv,?_⟩
  · change t.W*V = _
    rw [hy,mul_assoc]
  rw [Ω_mul hp sel.added_pos,Fintype.card_prod]
  let N := Fintype.card t.Idx
  let n := number S K m
  have h1 : N ≤ N*n := Nat.le_mul_of_pos_right _ (number_pos S K m)
  have h2 : n ≤ N*n := Nat.le_mul_of_pos_left _ t.pos
  refine (Nat.add_le_add hb sel.omega_added).trans ?_
  change 800000*k*N^2+800000*n^2 ≤ 800000*(k+1)*(N*n)^2
  linarith [Nat.mul_le_mul_left (800000*k) (Nat.pow_le_pow_left h1 2),
    Nat.pow_le_pow_left h2 2]
end
end E257.Box

/- Iterate257 -/
namespace E257.Box
open Finset Real CRT
open scoped Classical
noncomputable section
variable {K H s Λ W₀ r₀ k A A' B m R C : ℕ} {S : Finset ℕ}

theorem Frame.relax (hf : Frame s Λ k A B S) (h : A ≤ A') : Frame s Λ k A' B S := by
  obtain ⟨a,d,b,hh,hs⟩ := hf.codes
  refine ⟨hf.positive,hf.max.trans h,hf.lesser,a,d,b,?_,hs⟩
  exact {hh with
    alpha := fun i hi => ⟨(hh.alpha i hi).1,(hh.alpha i hi).2.trans h⟩
    delta := fun i hi => ⟨(hh.delta i hi).1,(hh.delta i hi).2.trans h⟩}

theorem Ready.relax {f : ℕ → ℤ} {R' : ℕ} (hr : Ready S K B R f) (h : R ≤ R') :
    Ready S K B R' f :=
  ⟨hr.affine,fun j hj hj' => (hr.early j hj hj').mono h⟩

theorem Tower.append (t : Tower K H k W₀ r₀) (hr : ∀ i, Ready S K B R (t.h i))
    (sel : Selected S K H m R A B Λ s k t.W C) :
    ∃ u : Tower K H (k+1) W₀ r₀, u.W = modulus S K m B t.W C ∧
      Fintype.card u.Idx = Fintype.card t.Idx * number S K m ∧
      ∀ i, Ready (advance S B (offset t.W C) t.W) K (offset t.W C * B)
        (nextRadius K m (Fintype.card ↥S) R) (u.h i) := by
  obtain ⟨r',hc⟩ := sel.classes t.r
  let u : Tower K H (k+1) W₀ r₀ :=
    { Idx := t.Idx × Pick S K m
      pos := by rw [Fintype.card_prod]; exact Nat.mul_pos t.pos (number_pos S K m)
      W := modulus S K m B t.W C
      r := r'
      lab := newLab t.lab k B t.W C
      h := newShift t.h B t.W C
      modpos := sel.modulus_pos
      growth := t.omega_step sel
      prev := fun i j y hy => t.prev i.1 j y (hc.previous (w:=i.2) hy)
      track := fun i => (t.track i.1).next sel hc (hr i.1) i.2
      unique := by
        intro i i' j j' hj hJ hj' hJ' he
        obtain ⟨he1,he2⟩ := sel.distinct (hr i.1) (hr i'.1) hj hJ hj' hJ'
          (w:=i.2) (w':=i'.2) he
        obtain ⟨he3,he4⟩ := t.unique _ _ _ _ hj hJ hj' hJ' he1
        exact ⟨Prod.ext he3 he2,he4⟩
      few := sel.few t.few hr }
  exact ⟨u,rfl,Fintype.card_prod _ _,fun i => sel.next (hr i.1) i.2⟩

theorem Plan.sized (p : Plan K H s Λ W₀) (hk : k ≤ s) (hf : Frame s Λ k (p.caps k) B S) :
    Sized S K H (p.widths k) (p.radii k) (p.caps k) B Λ :=
  ⟨hf.basis hk,p.room k hk S hf.count,p.high.trans (p.floor k hk),p.floor k hk,
    p.slots.trans (p.floor k hk),hf.max⟩

theorem Plan.iterate (p : Plan K H s Λ W₀) {a R₀ : ℕ}
    (h : First a R₀ (K+1) H W₀ r₀) (hw : 0 < W₀) (hk : k ≤ s) :
    ∃ (t : Tower K H k W₀ r₀) (S : Finset ℕ) (B : ℕ),
      t.W ≤ p.caps k ∧ Fintype.card t.Idx ≤ p.M^k ∧
      Frame s Λ k (p.caps k) B S ∧ ∀ i, Ready S K B (p.radii k) (t.h i) := by
  induction k with
  | zero =>
    obtain ⟨t,hW,hN,hh⟩ := Tower.base h hw
    refine ⟨t,∅,1,hW.symm ▸ p.init,by rw [hN,pow_zero],
      first_frame p.amin (hw.trans_le p.init) _,fun i => ?_⟩
    rw [show t.h i = (fun j : ℕ => (j:ℤ)) from funext (hh i)]
    exact start_ready _ _
  | succ k ih =>
    obtain ⟨t,S,B,hw',hN,hf,hr⟩ := ih (by omega)
    have hn := number_pos S K (p.widths k)
    have hsize := p.size k hk S hf.count
    obtain ⟨ht,hroom⟩ := p.admiss _ (p.floor k (by omega)) _ hn hsize
    have hsmall (q : ℕ) (hq : q.Prime) (hle : q ≤ 2*number S K (p.widths k)) : q ∣ t.W :=
      (p.small q hq (hle.trans (Nat.mul_le_mul_left _ hsize))).trans t.prev_dvd
    obtain ⟨C,sel⟩ := choose_stage (p.sized (by omega) hf) hf hk p.minK
      t.modpos hw' ht hroom hsmall
    obtain ⟨u,hWu,hNu,hru⟩ := t.append hr sel
    obtain ⟨_,_,hf',hmod⟩ := sel.growth
    have hcap := p.scale k hk _ hn hsize
    exact ⟨u,_,_,hWu.le.trans (hmod.trans hcap),
      hNu.le.trans ((Nat.mul_le_mul hN hsize).trans_eq (pow_succ _ _).symm),
      hf'.relax hcap,fun i => (hru i).relax (p.radial k hk _ hf.count)⟩

theorem Plan.terminal (p : Plan K H s Λ W₀) {a R₀ : ℕ}
    (h : First a R₀ (K+1) H W₀ r₀) (hw : 0 < W₀) :
    ∃ t : Tower K H s W₀ r₀, t.W ≤ p.caps s ∧ Fintype.card t.Idx ≤ p.M^s ∧
      ∀ i j, 1 ≤ j → j ≤ H → (t.h i j).natAbs ≤ p.caps s ^ 3 := by
  obtain ⟨t,_,_,hW,hN,hf,hr⟩ := p.iterate h hw (le_refl s)
  exact ⟨t,hW,hN,fun i _ hj hj' => ((p.sized le_rfl hf).shift p.minK (hr i) hj hj').abs⟩
end
end E257.Box

/- Envelope257 -/
namespace E257.Box
open Finset
noncomputable section

def Under (X a y : ℕ) := y ≤ X^a
variable {X a b x y : ℕ}

theorem Under.one (h : x ≤ X) : Under X 1 x := by simpa [Under] using h
theorem Under.mul (hx : Under X a x) (hy : Under X b y) : Under X (a+b) (x*y) := by
  unfold Under; rw [pow_add]; exact Nat.mul_le_mul hx hy
theorem Under.mono (hx : Under X a x) (hX : 1 ≤ X) (h : a ≤ b) : Under X b x :=
  le_trans hx (Nat.pow_le_pow_right hX h)
theorem Under.add (hx : Under X a x) (hy : Under X a y) (hX : 2 ≤ X) :
    Under X (a+1) (x+y) := by
  unfold Under; rw [pow_succ]
  exact (Nat.add_le_add hx hy).trans (by rw [← mul_two]; exact Nat.mul_le_mul_left _ hX)
theorem Under.pow (hx : Under X a x) (b : ℕ) : Under X (a*b) (x^b) := by
  unfold Under; rw [pow_mul]; exact Nat.pow_le_pow_left hx b

def stepExp (K : ℕ) := 100*(places K+1)
def rad (K k : ℕ) := K^(stepExp K^k)
def width (K k : ℕ) := 4*K*rad K k
def bound (K s D : ℕ) := rad K (s+1)^D
def expand (s M : ℕ) := charge s M * (20*(M+1))
def cap (Λ W s M k : ℕ) := (Λ*W)^(expand s M ^ k)

variable {K k s D d : ℕ}

theorem rad_ge (_hK : 1000 ≤ K) (k : ℕ) : K ≤ rad K k :=
  Nat.le_self_pow (by unfold stepExp; positivity) _

theorem rad_mono (hK : 1000 ≤ K) (h : k ≤ s) : rad K k ≤ rad K s :=
  Nat.pow_le_pow_right (by omega)
    (Nat.pow_le_pow_right (by unfold stepExp; positivity) h)

theorem rad_eq (K k : ℕ) : rad K (k+1) = rad K k ^ stepExp K := by
  rw [rad,pow_succ,pow_mul]; rfl

theorem rad_width (hK : 1000 ≤ K) (k : ℕ) :
    Under (rad K k) 3 (width K k) ∧ Under (rad K k) 4 (width K k + 1) := by
  have h := rad_ge hK k
  have h3 : Under (rad K k) 3 (width K k) :=
    ((Under.one (by omega : 4 ≤ rad K k)).mul (Under.one h)).mul (Under.one le_rfl)
  exact ⟨h3,h3.add ((Under.one (by omega : 1 ≤ rad K k)).mono
    (by omega) (by decide)) (by omega)⟩

theorem rad_digit (hK : 1000 ≤ K) (k : ℕ) :
    Under (rad K k) 9 (Q K (width K k)) ∧
    Under (rad K k) 7 (digitBound K (width K k)) := by
  have h := rad_ge hK k
  have h1 := (Under.one h).add (Under.one (by omega : 1 ≤ rad K k)) (by omega)
  have h2 := (rad_width hK k).2
  exact ⟨((Under.one (hK.trans h)).mul (h1.pow 2)).mul h2,
    ((Under.one (by omega : 10 ≤ rad K k)).mul h1).mul h2⟩

theorem rad_next (hK : 1000 ≤ K) (hL : places K ≤ K) (hd : d+1 ≤ K) (k : ℕ) :
    nextRadius K (width K k) d (rad K k) ≤ rad K (k+1) := by
  have h := rad_ge hK k
  obtain ⟨hQ,hb⟩ := rad_digit hK k
  have h1 := Under.one (hd.trans h)
  have ht : Under (rad K k) 16 (termBound K (width K k) d) :=
    h1.mul (h1.mul (hb.mul hb))
  have hr := (Under.one (hL.trans h)).mul ((hQ.pow (places K)).mul ht)
  have hd' := (Under.one (by omega : d ≤ rad K k)).mul (Under.one (le_refl (rad K k)))
  rw [rad_eq]
  exact (((hd'.mono (by omega) (by omega)).add hr (by omega)).mono
    (by omega) (by unfold stepExp; omega) : Under _ (stepExp K) _)

theorem rad_number (S : Finset ℕ) (hK : 1000 ≤ K) (hk : k ≤ s)
    (hd : Fintype.card ↥S+1 ≤ D) :
    number S K (width K k) ≤ bound K s D := by
  rw [number,Fintype.card_coe,bound,rad_eq,← pow_mul]
  refine (strings_count _ _ _).2.trans ?_
  have h := rad_ge hK k
  have h2 := Under.one (by omega : 2 ≤ rad K k)
  have h1 := Under.one (by omega : 1 ≤ rad K k)
  have ht := ((Under.one (by omega : 4 ≤ rad K k)).mul (Under.one h)).add
    (h2.mono (by omega) (by decide : 1 ≤ 1+1)) (by omega)
  have hm := (h2.mul (rad_width hK k).1).add
    (h1.mono (by omega) (by decide : 1 ≤ 1+3)) (by omega)
  have hh := (ht.mul (hm.pow (Fintype.card ↥S))).pow (places K)
  refine le_trans hh ?_
  refine (Nat.pow_le_pow_left (rad_mono hK hk) _).trans
    (Nat.pow_le_pow_right (by have := rad_ge hK s; omega) ?_)
  unfold stepExp
  nlinarith [Nat.mul_le_mul_right (places K) hd]
end
end E257.Box

/- FinitePlan257 -/
namespace E257.Box
open Real Finset
open scoped Classical
noncomputable section
variable {K H s k Λ W₀ D M : ℕ}

theorem rad_room (hK : 1000 ≤ K) (hh : K+1 ≤ H) (hs : H*rad K (s+1) ≤ Λ)
    (hk : k ≤ s) (S : Finset ℕ) (hd : Fintype.card ↥S+1 ≤ K) :
    Room S K H (width K k) (rad K k) Λ := by
  let d := Fintype.card ↥S
  have h : K ≤ rad K k := rad_ge hK k
  have h0 : 1 ≤ rad K k := by omega
  have hd' := Under.one ((Nat.le_succ _).trans (hd.trans h))
  have hs' := rad_mono hK (Nat.succ_le_succ hk)
  rw [rad_eq K k] at hs'
  have hu : rad K (s+1) < Λ := by
    have hp : 0 < rad K (s+1) := lt_of_lt_of_le (by omega) (rad_ge hK _)
    exact lt_of_lt_of_le (by nlinarith : rad K (s+1) < H*rad K (s+1)) hs
  refine ⟨Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hd),⟨?_,?_⟩,?_⟩
  · have h1 := (Under.one (hd.trans h)).mul ((rad_digit hK k).1.pow (places K))
    have h2 := h1.mono h0 (show 1+9*places K ≤ stepExp K by unfold stepExp; omega)
    exact_mod_cast lt_of_le_of_lt (le_trans h2 hs') hu
  · have h1 := ((Under.one (by omega : 8 ≤ rad K k)).mul hd').mul (rad_width hK k).1
    have h2 := h1.mono h0 (show 1+1+3 ≤ stepExp K by unfold stepExp; omega)
    exact_mod_cast le_trans h2 (hs'.trans hu.le)
  · have h1 := ((Under.one (by omega : 24 ≤ rad K k)).mul hd').mul (Under.one (le_refl (rad K k)))
    have h2 := h1.mono h0 (show 1+1+1 ≤ stepExp K by unfold stepExp; omega)
    have h3 := (Nat.mul_le_mul_left H (le_trans h2 hs')).trans hs
    have h4 : 8*Fintype.card ↥S*(3*H*rad K k) ≤ Λ := by linarith
    exact_mod_cast h4

theorem bound_pos (hk : 1000 ≤ K) (s D : ℕ) : 0 < bound K s D :=
  pow_pos (lt_of_lt_of_le (by omega) (rad_ge hk _)) _

theorem cap_floor (hW : 0 < W₀) (hM : 0 < M) (Λ s k : ℕ) :
    Λ ≤ cap Λ W₀ s M k := by
  have hp : 0 < expand s M := by unfold expand charge; positivity
  exact (Nat.le_mul_of_pos_right _ hW).trans (Nat.le_self_pow (by positivity) _)

theorem cap_step (hW : 0 < W₀) (hM : 0 < M) (hΛ : 1 < Λ)
    {n : ℕ} (hn : n ≤ M) :
    enlarge (cap Λ W₀ s M k) s n ≤ cap Λ W₀ s M (k+1) := by
  have hp : 0 < cap Λ W₀ s M k := lt_of_lt_of_le (by omega) (cap_floor hW hM _ _ _)
  rw [enlarge,heightAt,← pow_mul,show cap Λ W₀ s M (k+1) =
    cap Λ W₀ s M k ^ expand s M by rw [cap,pow_succ,pow_mul]; rfl]
  apply Nat.pow_le_pow_right hp
  unfold expand charge
  gcongr

structure Inputs (K H s Λ W₀ D : ℕ) : Prop where
  kmin : 1000 ≤ K
  large : K+1 ≤ H
  high : 8*(K+H+1) ≤ Λ
  slots : places K ≤ K
  room : H*rad K (s+1) ≤ Λ
  dimension : ∀ k ≤ s, (Branch.mono 1 k).card ≤ D
  dim_le : D ≤ K
  positive : 0 < W₀
  small : ∀ p : ℕ, p.Prime → p ≤ 2*bound K s D → p ∣ W₀
  admiss : ∀ A ≥ Λ, ∀ n, 0 < n → n ≤ bound K s D →
    1 < log (heightAt A s n) ∧ Sieve.Room (log (heightAt A s n)) n
      (Sieve.depth (log (heightAt A s n)))

def Inputs.plan (h : Inputs K H s Λ W₀ D) : Plan K H s Λ W₀ := by
  have hk := h.kmin
  have hh := h.high
  have hΛ : 1 < Λ := by omega
  have hp := bound_pos hk s D
  exact {
    amin := hΛ
    minK := by omega
    minH := h.large
    high := hh
    slots := h.slots.trans (by omega)
    M := bound K s D
    pos := hp
    small := h.small
    radii := rad K
    widths := width K
    caps := cap Λ W₀ s (bound K s D)
    init := by rw [cap,pow_zero,pow_one]; exact Nat.le_mul_of_pos_left _ (by omega)
    floor := fun k _ => cap_floor h.positive hp Λ s k
    room := fun k hks S hd => rad_room hk h.large h.room hks S
      ((hd.trans (h.dimension k hks)).trans h.dim_le)
    size := fun k hks S hd => rad_number S hk hks.le (hd.trans (h.dimension k hks.le))
    radial := fun k hks _ hd => rad_next hk h.slots
      ((hd.trans (h.dimension k hks.le)).trans h.dim_le) k
    scale := fun _ _ _ _ hn => cap_step h.positive hp hΛ hn
    admiss := h.admiss }
end
end E257.Box

/- LogPlaces257 -/
namespace E257.Box
open Finset Real Filter
open scoped Classical
noncomputable section
variable {K : ℕ} {γ ε : ℝ}

theorem clog_bound (hK : 1000 ≤ K) (hl : 1 ≤ log K) {n : ℕ} (hn : n ≤ 2*K+1) :
    (Nat.clog 2 n:ℝ) ≤ 11*log K := by
  let m := ⌈10*log K⌉₊
  have hm : 10*log K ≤ (m:ℝ) := Nat.le_ceil _
  have hn' : (n:ℝ) ≤ (K:ℝ)^2 := by exact_mod_cast (by nlinarith : n ≤ K^2)
  have hK' : 0 < (K:ℝ) := by exact_mod_cast (by omega : 0 < K)
  have he : (K:ℝ)^2 ≤ (2:ℝ)^m := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),log_pow,log_pow]
    push_cast
    nlinarith [log_two_gt_d9]
  have h1 : Nat.clog 2 n ≤ m := Nat.clog_le_of_le_pow (by exact_mod_cast hn'.trans he)
  have h2 : (m:ℝ) < 10*log K+1 := Nat.ceil_lt_add_one (by linarith)
  exact (Nat.cast_le.mpr h1).trans (by linarith)

theorem step_bound (hK : 1000 ≤ K) (hl : 2000000 ≤ log K) :
    (stepExp K:ℝ) ≤ (log K)^3 := by
  have h1 := clog_bound hK (by linarith) (show K+1 ≤ 2*K+1 by omega)
  have h2 := clog_bound hK (by linarith) (show 2*K+1 ≤ 2*K+1 by omega)
  unfold stepExp places copies levels
  push_cast
  have h3 := mul_le_mul h1 h2 (by positivity) (by linarith)
  have h4 : 1 ≤ (log K)^2 := one_le_pow₀ (by linarith)
  linarith [mul_le_mul_of_nonneg_right hl (sq_nonneg (log K))]

theorem logNat : Tendsto (fun K : ℕ => log (K:ℝ)) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

theorem log_root (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, log x ≤ ε*√x := by
  filter_upwards [(isLittleO_log_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).def hε,
    eventually_ge_atTop (1:ℝ)] with x h hx
  rw [Real.norm_of_nonneg (log_nonneg hx),
      Real.norm_of_nonneg (rpow_nonneg (by linarith) _),← Real.sqrt_eq_rpow] at h
  exact h

theorem stages_le (hg : 0 < γ) :
    ∀ᶠ K : ℕ in atTop, ∀ s : ℕ, (s:ℝ) ≤ γ*√(log K) →
      (s:ℝ)+1 ≤ (γ+1)*√(log K) ∧ (s:ℝ)+1 ≤ log K := by
  filter_upwards [logNat.eventually (eventually_ge_atTop ((γ+1)^2))] with K h
  intro s hs
  have h1 : γ+1 ≤ √(log K) := Real.le_sqrt_of_sq_le h
  have h2 : (s:ℝ)+1 ≤ (γ+1)*√(log K) := by linarith
  exact ⟨h2,h2.trans ((mul_le_mul_of_nonneg_right h1 (sqrt_nonneg _)).trans_eq
      (mul_self_sqrt (by linarith [sq_nonneg (γ+1)])))⟩

theorem subpower (hg : 0 < γ) (hε : 0 < ε) :
    ∀ᶠ K : ℕ in atTop, ∀ s : ℕ, (s:ℝ) ≤ γ*√(log K) →
      ((stepExp K:ℝ)^(s+1)) * log K * (s+1) ≤ (K:ℝ)^ε ∧
        (places K:ℝ) ≤ (K:ℝ)^ε := by
  let δ := ε/(5*(γ+1))
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [eventually_ge_atTop (1000:ℕ),logNat.eventually (eventually_ge_atTop 2000000),
    stages_le hg,logNat.eventually (log_root hd)] with K hk hl hs hr
  intro s h
  obtain ⟨hs1,hs2⟩ := hs s h
  have hl1 : 1 ≤ log K := by linarith
  have hK : 0 < (K:ℝ) := by exact_mod_cast (by omega : 0 < K)
  have he : (log K)^(3*(s+1)+2) ≤ (K:ℝ)^ε := by
    have hl' : 0 < log K := by linarith
    rw [Real.rpow_def_of_pos hK,← log_le_iff_le_exp (by positivity),log_pow]
    push_cast
    have h3 : 3*((s:ℝ)+1)+2 ≤ 5*(γ+1)*√(log K) := by linarith [Nat.cast_nonneg (α:=ℝ) s]
    refine (mul_le_mul h3 hr (log_nonneg hl1) (by positivity)).trans_eq ?_
    have he' : 5*(γ+1)*δ = ε := by unfold δ; field_simp
    calc
      _ = (5*(γ+1)*δ)*(√(log K)*√(log K)) := by ring
      _ = _ := by rw [he',mul_self_sqrt hl'.le,mul_comm]
  have hstep := step_bound hk hl
  constructor
  · refine le_trans ?_ he
    rw [pow_add (log K),pow_mul (log K),sq,mul_assoc]
    exact mul_le_mul (pow_le_pow_left₀ (by positivity) hstep _)
      (mul_le_mul_of_nonneg_left hs2 (by linarith)) (by positivity) (by positivity)
  · have hp : (places K:ℝ) ≤ stepExp K := by
      exact_mod_cast (by unfold stepExp; omega : places K ≤ stepExp K)
    exact ((hp.trans hstep).trans (pow_le_pow_right₀ hl1 (by omega : 3 ≤ 3*(s+1)+2))).trans he
end
end E257.Box

/- RowThreshold257 -/
namespace E257.Box
open Finset Real Filter
open scoped Classical
noncomputable section
variable {K s D : ℕ} {γ a β : ℝ}

theorem log_bound (_hk : 1000 ≤ K) (s D : ℕ) :
    log (bound K s D) = D*((stepExp K:ℝ)^(s+1)*log K) := by
  rw [bound,Nat.cast_pow,log_pow,rad,Nat.cast_pow,log_pow,Nat.cast_pow]

structure RowBudget (K s D : ℕ) (β : ℝ) : Prop where
  large : 1000 ≤ K
  slots : places K ≤ K
  dim : ∀ k ≤ s, (Branch.mono 1 k).card ≤ D
  lower : 0 < D
  upper : D ≤ K
  stages : (s:ℝ)+1 ≤ log K
  budget : ((s:ℝ)+1)*log (bound K s D) ≤ (K:ℝ)^β

theorem row_budget (hg : 0 < γ) (hb : log 2 / 2 * γ^2 < β) (hb' : β < 1) :
    ∀ᶠ K : ℕ in atTop, ∀ s : ℕ, (s:ℝ) ≤ γ*√(log K) → ∃ D, RowBudget K s D β := by
  obtain ⟨a,ha,ha'⟩ := exists_between hb
  have ha0 : 0 < a := lt_trans (by have := log_pos (by norm_num : (1:ℝ)<2); positivity) ha
  filter_upwards [SmallRadix.reduced_asymptotic ha,subpower hg (sub_pos.mpr ha'),
    stages_le hg,eventually_ge_atTop (1000:ℕ)] with K hd hp hl hk
  intro s hs
  let D := ⌊(K:ℝ)^a⌋₊
  have hK : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  have hK' : 0 < (K:ℝ) := zero_lt_one.trans_le hK
  have hD : (D:ℝ) ≤ (K:ℝ)^a := Nat.floor_le (by positivity)
  have h1 : ∀ b : ℝ, b ≤ 1 → (K:ℝ)^b ≤ K := by
    intro b he
    exact (rpow_le_rpow_of_exponent_le hK he).trans_eq (rpow_one _)
  obtain ⟨hu,hp'⟩ := hp s hs
  refine ⟨D,hk,Nat.cast_le.mp (hp'.trans (h1 _ (by linarith))),?_,
    Nat.floor_pos.mpr (one_le_rpow hK ha0.le),Nat.cast_le.mp (hD.trans (h1 _ (by linarith))),
    (hl s hs).2,?_⟩
  · intro k hks
    exact Nat.le_floor (hd k ((Nat.cast_le.mpr hks).trans hs))
  · rw [log_bound hk]
    calc
      _ = (D:ℝ)*((stepExp K:ℝ)^(s+1)*log K*(s+1)) := by ring
      _ ≤ (K:ℝ)^a * (K:ℝ)^(β-a) := mul_le_mul hD hu
        (by have := log_nonneg hK; positivity) (by positivity)
      _ = _ := by rw [← rpow_add hK',add_sub_cancel]

theorem RowBudget.pow_bound (h : RowBudget K s D β) :
    (bound K s D:ℝ)^s ≤ exp ((K:ℝ)^β) := by
  have h1 : 1 ≤ (bound K s D:ℝ) := by exact_mod_cast bound_pos h.large s D
  rw [← log_le_iff_le_exp (pow_pos (zero_lt_one.trans_le h1) _),log_pow]
  exact le_trans (mul_le_mul_of_nonneg_right (by linarith : (s:ℝ) ≤ s+1)
    (log_nonneg h1)) h.budget

theorem RowBudget.rad_bound (h : RowBudget K s D β) :
    rad K (s+1) ≤ bound K s D ∧ K ≤ bound K s D := by
  have h1 : rad K (s+1) ≤ bound K s D := Nat.le_self_pow h.lower.ne' _
  exact ⟨h1,(rad_ge h.large (s+1)).trans h1⟩
end
end E257.Box

/- ExpandBound257 -/
namespace E257.Box
open Finset Real Filter
open scoped Classical
noncomputable section
variable {K H s D M R Λ W : ℕ} {γ β β' : ℝ}

theorem sep_power {b c : ℝ} (h : b < c) {M : ℝ} (_hm : 0 < M) :
    ∀ᶠ K : ℕ in atTop, M * (K:ℝ)^b ≤ (K:ℝ)^c := by
  filter_upwards [(tendsto_rpow_atTop (sub_pos.mpr h) |>.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually (eventually_ge_atTop M),
      eventually_gt_atTop (0:ℕ)] with K hK hk
  have h1 : M ≤ (K:ℝ)^(c-b) := hK
  rw [rpow_sub (by positivity : 0 < (K:ℝ))] at h1
  exact (le_div_iff₀ (by positivity)).mp h1

theorem expand_le (hm : 1000 ≤ M) (hs : (s:ℝ)+1 ≤ log M) :
    expand s M ≤ M^8 := by
  have h1 : 2^(s+1) ≤ M := by
    have hm' : 0 < (M:ℝ) := by exact_mod_cast (show 0 < M by omega)
    have h2 : (2:ℝ)^(s+1) ≤ M := by
      rw [← log_le_log_iff (by positivity) hm',log_pow]
      push_cast
      exact (mul_le_of_le_one_right (by positivity) (by linarith [log_two_lt_d9])).trans hs
    exact_mod_cast h2
  have hb : Under M 3 100000000 :=
    le_trans (by norm_num : 100000000 ≤ (1000:ℕ)^3) (Nat.pow_le_pow_left hm _)
  have hm1 := Under.one (le_refl M)
  have hm2 := hm1.add (Under.one (by omega : 1 ≤ M)) (by omega)
  exact ((hb.mul hm1).mul (Under.one h1)).mul
    ((Under.one (by omega : 20 ≤ M)).mul hm2)

theorem RowBudget.expand_bound (h : RowBudget K s D β)
    (hb : 10*(K:ℝ)^β ≤ log H) (hh : 0 < H) :
    let M := bound K s D
    M^10 ≤ H ∧ expand s M ^ s ≤ H := by
  let M := bound K s D
  have hm : 1000 ≤ M := h.large.trans h.rad_bound.2
  have hm' : (1:ℝ) ≤ M := by exact_mod_cast (by omega : 1 ≤ M)
  have hK' : (0:ℝ) < K := by have := h.large; positivity
  have hs := h.stages.trans (log_le_log hK' (Nat.cast_le.mpr h.rad_bound.2))
  have he := expand_le hm hs
  have hmax : M^(10*(s+1)) ≤ H := by
    have hh' : (M:ℝ)^(10*(s+1)) ≤ H := by
      rw [← log_le_log_iff (pow_pos (zero_lt_one.trans_le hm') _) (by positivity),log_pow]
      push_cast
      linarith [h.budget]
    exact_mod_cast hh'
  refine ⟨(Nat.pow_le_pow_right (by omega : 0 < M) (by omega : 10 ≤ 10*(s+1))).trans hmax,?_⟩
  refine (Nat.pow_le_pow_left he s).trans ?_
  rw [← pow_mul]
  exact (Nat.pow_le_pow_right (by omega : 0 < M) (by omega : 8*s ≤ 10*(s+1))).trans hmax

theorem log_initial (hh : 1000 ≤ H) (hr : R ≤ H) (hm : M ≤ H) (hw : 0 < W)
    (hu : W ≤ (2*M*H+1)^((2*M*H+2)*CRT.depth R H)) : log W ≤ (H:ℝ)^12 := by
  have h : 2 ≤ H := by omega
  have h1 : Under H 1 H := Under.one le_rfl
  have h2 := Under.one h
  have h3 := Under.one (show 1 ≤ H by omega)
  have hl := (h2.mul (Under.one hm)).mul h1
  have hl1 : Under H 4 (2*M*H+1) := hl.add (h3.mono (by omega) (by decide)) h
  have hl2 : Under H 4 (2*M*H+2) := hl.add (h2.mono (by omega) (by decide)) h
  have hd' : Under H 4 (CRT.depth R H) := by
    have h3' : H+H+1 ≤ H^2 := by nlinarith
    have h4 : (R+2) ≤ H^2 - 1 := by
      have : R+2+1 ≤ H^2 := by nlinarith
      omega
    have h5 := Nat.mul_le_mul h4 h3'
    unfold Under CRT.depth
    rw [Nat.sub_mul,one_mul] at h5
    rw [show (4:ℕ) = 2+2 from rfl,pow_add]
    have h6 : 1 ≤ H^2 := Nat.one_le_pow _ _ (by omega)
    have h7 : H^2 ≤ H^2 * H^2 := Nat.le_mul_of_pos_left _ h6
    omega
  have hprod : ((2*M*H+2)*CRT.depth R H)*(2*M*H+1) ≤ H^12 := (hl2.mul hd').mul hl1
  have hlog := log_le_log (by positivity : (0:ℝ) < W) (Nat.cast_le.mpr hu)
  rw [Nat.cast_pow, log_pow] at hlog
  refine hlog.trans ((mul_le_mul_of_nonneg_left (Real.log_le_self (by positivity))
    (by positivity)).trans ?_)
  exact_mod_cast hprod
end
end E257.Box

/- Avail257 -/
namespace E257.Box
open Finset Real Filter
open scoped Classical
noncomputable section
variable {K H s D M R Λ W : ℕ} {β : ℝ}

def Limit (H : ℕ) := ⌈exp (H:ℝ)⌉₊
structure Avail (H : ℕ) : Prop where
  big : 1000 ≤ H
  high : H^2 ≤ Limit H
  lo : (H:ℝ) ≤ log (Limit H)
  hi : log (Limit H) ≤ 2*H
  use : ∀ T : ℝ, (H:ℝ) ≤ T → 1 < T ∧ ∀ n : ℕ, 0 < n → n^10 ≤ H →
    Sieve.Room T n (Sieve.depth T)

theorem available : ∀ᶠ H : ℕ in atTop, Avail H := by
  have h1 := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1)).def
    (by norm_num : (0:ℝ)<1/2)
  obtain ⟨T₀,hT⟩ := eventually_atTop.1 (Sieve.regular (zero_lt_one : (0:ℝ)<1))
  filter_upwards [eventually_ge_atTop (1000:ℕ),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually h1,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop T₀)] with H hh hl he
  have h0 : (1:ℝ) ≤ H := by exact_mod_cast (by omega : 1 ≤ H)
  have h0' := zero_lt_one.trans_le h0
  have h2 : exp H ≤ (Limit H:ℝ) := Nat.le_ceil _
  have h3 := (exp_pos _).trans_le h2
  rw [rpow_one,Real.norm_of_nonneg (log_nonneg h0),Real.norm_of_nonneg h0'.le] at hl
  refine ⟨hh,?_,(le_log_iff_exp_le h3).mpr h2,?_,?_⟩
  · have h4 : (H:ℝ)^2 ≤ exp H := by
      rw [← log_le_iff_le_exp (by positivity),log_pow]; push_cast; linarith
    exact_mod_cast h4.trans h2
  · have hl' : (Limit H:ℝ) < exp H+1 := Nat.ceil_lt_add_one (exp_pos _).le
    rw [log_le_iff_le_exp h3,two_mul,exp_add]
    nlinarith [add_one_le_exp (H:ℝ)]
  · intro T ht
    have h4 := hT T (le_trans he ht)
    refine ⟨h4.1,fun n hn hn' => (h4.2 n hn ?_).1⟩
    have hn1 : (n:ℝ)^10 ≤ T := (by exact_mod_cast hn' : (n:ℝ)^10 ≤ H).trans ht
    have hn2 := rpow_le_rpow (by positivity) hn1 (by norm_num : (0:ℝ)≤1/10)
    rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ (n:ℝ))] at hn2
    norm_num at hn2
    exact hn2

theorem Avail.admiss (h : Avail H) (hm : M^10 ≤ H) (s : ℕ) (A : ℕ) (ha : Limit H ≤ A)
    (n : ℕ) (hn : 0 < n) (hn' : n ≤ M) :
    1 < log (heightAt A s n) ∧ Sieve.Room (log (heightAt A s n)) n
      (Sieve.depth (log (heightAt A s n))) := by
  have hl : 2 ≤ Limit H := by
    have h1 := (Nat.pow_le_pow_left h.big 2).trans h.high
    omega
  have h1 := (height_lb (hl.trans ha) hn s).2
  have h2 := h.lo.trans (log_le_log (by exact_mod_cast (by omega : 0 < Limit H))
    (Nat.cast_le.mpr (ha.trans ((by omega : A ≤ 4*A).trans h1))))
  have h3 := h.use _ h2
  exact ⟨h3.1,h3.2 n hn ((Nat.pow_le_pow_left hn' 10).trans hm)⟩

theorem Avail.cap_bound (h : Avail H) (hw : 0 < W) (hl : log W ≤ (H:ℝ)^12)
    (he : expand s M ^ s ≤ H) :
    log (cap (Limit H) W s M s) ≤ (H:ℝ)^14 := by
  have hH : (2:ℝ) ≤ H := by exact_mod_cast (show 2 ≤ H by have := h.big; omega)
  have h1 : (0:ℝ) < Limit H := (exp_pos _).trans_le (Nat.le_ceil _)
  have h2 : 2*(H:ℝ) ≤ (H:ℝ)^12 := by
    refine le_trans ?_ (pow_le_pow_right₀ (by linarith : 1 ≤ (H:ℝ)) (by decide : 2 ≤ 12))
    nlinarith
  rw [cap,Nat.cast_pow,log_pow,Nat.cast_mul,log_mul h1.ne' (by positivity)]
  calc
    _ ≤ (H:ℝ)*(2*H^12) := by
      have h3 : log (Limit H) + log W ≤ 2*(H:ℝ)^12 := by linarith [h.hi]
      exact (mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)).trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) (by positivity))
    _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hH (show (0:ℝ) ≤ (H:ℝ)^13 by positivity)]
end
end E257.Box

/- Tables257 -/
namespace E257.Box
open Finset Real Filter CRT
open scoped Classical
noncomputable section
variable {K H s D R a W r : ℕ} {γ β β' : ℝ}

structure Tables (K H s R a : ℕ) (β : ℝ) where
  W₀ : ℕ
  r₀ : ℕ
  t : Tower K H s W₀ r₀
  init : First a R (K+1) H W₀ r₀
  big : 1000 ≤ K
  room : K+1 ≤ H
  length : (s:ℝ)+1 ≤ log K
  level : 10*(K:ℝ)^β ≤ log H
  positive : H < W₀
  small : ∀ p : ℕ, p.Prime → p ≤ 2*H*H → p ∣ W₀
  rows : (Fintype.card t.Idx:ℝ) ≤ exp ((K:ℝ)^β)
  modsize : (t.W:ℝ) ≤ exp ((H:ℝ)^14)
  shifts : ∀ i j, 1 ≤ j → j ≤ H → ((t.h i j).natAbs:ℝ) ≤ exp (3*(H:ℝ)^14)

theorem Tables.card_le (u : Tables K H s R a β) : Fintype.card u.t.Idx ≤ H := by
  have hp : (0:ℝ) < H := by exact_mod_cast (by have := u.room; omega : 0 < H)
  have hle : (K:ℝ)^β ≤ log H := by linarith [u.level, show 0 ≤ (K:ℝ)^β by positivity]
  exact Nat.cast_le.mp (u.rows.trans ((exp_le_exp.mpr hle).trans_eq (exp_log hp)))

theorem build_tables (h : RowBudget K s D β) (hv : Avail H) (hr : R ≤ H)
    (ha : 0 < a) (ha' : a ≤ R) (hle : 10*(K:ℝ)^β ≤ log H) :
    Nonempty (Tables K H s R a β) := by
  have hK := h.large
  have hH := hv.big
  let M := bound K s D
  obtain ⟨hm,he⟩ := h.expand_bound hle (by omega)
  have hk : K ≤ M := h.rad_bound.2
  have hn : M < H := by
    have h1 : M^2 ≤ M^10 := Nat.pow_le_pow_right (by omega) (by decide)
    exact lt_of_lt_of_le (by nlinarith : M < M^2) (h1.trans hm)
  have hkh : K+1 ≤ H := by omega
  obtain ⟨W,r,hw,hup,hsmall,hres⟩ := small_primes ha ha' hkh (by
    nlinarith : a ≤ 2*H*H)
  have hw0 := Nat.zero_lt_of_lt hw
  have hp : Inputs K H s (Limit H) W D := by
    refine ⟨hK,hkh,?_,h.slots,?_,h.dim,h.upper,hw0,?_,hv.admiss hm s⟩
    · exact le_trans (by nlinarith : 8*(K+H+1) ≤ H^2) hv.high
    · exact (Nat.mul_le_mul_left H (h.rad_bound.1.trans hn.le)).trans ((sq H).symm.le.trans hv.high)
    · intro p hpr h1
      exact hsmall p hpr (h1.trans (by change 2*M ≤ 2*H*H; nlinarith))
  obtain ⟨t,ht,hN,hb⟩ := hp.plan.terminal (hres r (Nat.ModEq.refl _)) hw0
  have hlog := log_initial hH hr (le_refl H) hw0 hup
  have hcap := hv.cap_bound hw0 hlog he
  let L := cap (Limit H) W s M s
  have ht' : t.W ≤ L := ht
  have hL : 0 < L := t.modpos.trans_le ht'
  have hub : (L:ℝ) ≤ exp ((H:ℝ)^14) := (log_le_iff_le_exp (by positivity)).mp hcap
  refine ⟨W,r,t,hres r (Nat.ModEq.refl _),hK,hkh,h.stages,hle,hw,hsmall,?_,
    (Nat.cast_le.mpr ht').trans hub,?_⟩
  · have h1 : Fintype.card t.Idx ≤ M^s := hN
    exact le_trans (by exact_mod_cast h1 : (Fintype.card t.Idx:ℝ) ≤ (bound K s D:ℝ)^s) h.pow_bound
  · intro i j hj hj'
    have h1 : (t.h i j).natAbs ≤ L^3 := hb i j hj hj'
    refine (Nat.cast_le.mpr h1).trans ?_
    rw [Nat.cast_pow,show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) hub _

/-- The growing-row construction, for the two-symbol threshold. -/
theorem tables (hg : 0 < γ) (hb : log 2 / 2 * γ^2 < β) (hβ : β < β') (hβ' : β' < 1) :
    ∀ᶠ K : ℕ in atTop, ∀ s : ℕ, (s:ℝ) ≤ γ*√(log K) →
      ∀ H : ℕ, exp ((K:ℝ)^β') ≤ H → ∀ R ≤ H, ∀ a ∈ Icc 1 R,
        Nonempty (Tables K H s R a β) := by
  obtain ⟨h₀,hv⟩ := eventually_atTop.1 available
  have hp : 0 < β' :=
    (lt_trans (by have := log_pos (by norm_num : (1:ℝ)<2); positivity) hb).trans hβ
  have ht : Tendsto (fun K : ℕ => exp ((K:ℝ)^β')) atTop atTop :=
    tendsto_exp_atTop.comp ((tendsto_rpow_atTop hp).comp tendsto_natCast_atTop_atTop)
  filter_upwards [row_budget hg hb (hβ.trans hβ'),sep_power hβ (show (0:ℝ)<10 by norm_num),
    ht.eventually (eventually_ge_atTop (h₀:ℝ))] with K h hs hh
  intro s hsk H hH R hr a ha
  obtain ⟨_,hd⟩ := h s hsk
  have hv' := hv H (Nat.cast_le.mp (le_trans hh hH))
  obtain ⟨ha,ha'⟩ := mem_Icc.mp ha
  exact build_tables hd hv' hr ha ha' (hs.trans ((le_log_iff_exp_le
    ((exp_pos _).trans_le hH)).mpr hH))
end
end E257.Box
