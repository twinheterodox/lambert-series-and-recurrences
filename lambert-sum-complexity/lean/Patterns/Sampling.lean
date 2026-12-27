module
public import Patterns.Route

@[expose] public section

/- Adapted from C. M. Hong (26 December 2026), Erdős Problem 257,
   Growing Prime-Factor Bounds with a Small Radix. Lean certificate,
   https://doi.org/10.5281/zenodo.25645461 (CC BY 4.0).
   Ported from Lean 4.29 to 4.36 and regrouped by topic. -/

namespace E257.Grid
open Finset Real CRT Box Sieve
open scoped Classical
noncomputable section
variable {A : Set ℕ} {P : Scale} {K H R t₀ t : ℕ} {β : ℝ}


theorem prepare (g : Grid A P K H R t₀ t β) (h : Safe g) (c : g.I) {n m q a : ℕ}
    (hm : g.tab.t.W = g.L c*m) (ha : a ≡ g.r c [MOD g.W]) (hax : 2*√P.X < a)
    (hy : (a:ℤ)+g.h c (K+1) = ↑(g.L c*g.v*q))
    (hmax : ∀ z < n, ((a+g.W*z:ℕ):ℝ) ≤ 2*P.X) :
    ∃ f : g.I → ℕ → ℕ, ∀ S, Many S (log P.X) g.M n (fun _ => g.W) f →
    ∃ d : Draw g c, d.S = S ∧ ∀ z, d.m c z+K+1 = g.a*g.v*(q+m*z) := by
  have hx := h.high
  have hx0 : 0 ≤ P.X := by linarith
  have hs := h.shifts
  have hs' : exp (3*(H:ℝ)^14) ≤ √P.X := by linarith [sqrt_nonneg P.X]
  have hd (i : g.I) : (g.D i:ℝ) ≤ √P.X/2 := by
    have h1 := (Nat.cast_le.mpr (g.dle i)).trans g.tab.modsize
    have h2 := exp_le_exp.mpr (show (H:ℝ)^14 ≤ 3*(H:ℝ)^14 by
      linarith [show 0 ≤ (H:ℝ)^14 by positivity])
    linarith
  choose b hb hbi hbx using fun i : g.I => signed_shift hax
    ((hd i).trans (half_le_self (sqrt_nonneg P.X)))
    ((g.tab.shifts (g.idx i) 1 le_rfl ((Nat.le_add_left 1 K).trans g.tab.room)).trans hs')
    (g.shift i)
  let f (i : g.I) (j : ℕ) := b i+g.D i*j
  let startAt (i : g.I) (z : ℕ) := val (b i) g.W z / g.D i
  have hres (i : g.I) (j z : ℕ) : At (g.r c) g.W (val (f i j) g.W z) (g.h i j) := by
    have h1 : a + g.W*z ≡ g.r c [MOD g.W] := by
      simpa only [add_zero] using ha.add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right g.W z))
    have h2 := (Int.natCast_modEq_iff.mpr h1).add (Int.ModEq.refl (g.h i j))
    unfold At
    refine Int.ModEq.trans ?_ h2
    apply congrArg (fun x : ℤ => x % (g.W:ℤ))
    unfold f Sieve.val
    push_cast
    rw [hbi,g.shift i j]
    unfold Grid.h
    ring
  have heq (i : g.I) (j z : ℕ) : val (f i j) g.W z = g.D i*(startAt i z+j) := by
    obtain ⟨_,_,q,hq,_⟩ := g.factors (hres i 1 z) le_rfl ((Nat.le_add_left 1 K).trans g.tab.room)
    have h1 : g.D i ∣ Nat.gcd (val (f i 1) g.W z) g.tab.t.W := by rw [g.core_eq (hres i 1 z),hq]; exact dvd_mul_right _ _
    have h2 := h1.trans (Nat.gcd_dvd_left _ _)
    have h3 (l : ℕ) : val (f i l) g.W z = val (b i) g.W z + g.D i*l := by
      unfold f Sieve.val; omega
    rw [h3] at h2
    have h4 := (Nat.dvd_add_left (dvd_mul_right _ _)).mp h2
    rw [h3,mul_add]
    unfold startAt
    rw [Nat.mul_div_cancel' h4]

  refine ⟨f,?_⟩
  intro S hc
  have hpos : 0 < P.X := by linarith
  have hroot : 2*√P.X ≤ P.X := by nlinarith [sq_sqrt hx0]
  have hsmall (i : g.I) (z) (hz : z ∈ S) :
      (val (b i) g.W z:ℝ) ≤ 2*P.X + √P.X := by
    have h1 := hmax z (mem_range.mp (hc.sub hz))
    unfold Sieve.val
    push_cast at h1 ⊢
    linarith [hbx i]
  have hall (i : g.I) (j : ℕ) : (f i j : ℤ) = a + g.h i j := by
    unfold f; push_cast; rw [hbi,g.shift i j]; unfold Grid.h; ring

  refine ⟨⟨n,f,startAt,S,hc,hres,heq,?_,?_,?_⟩,rfl,?_⟩
  · intro i i' j he
    apply Int.ofNat_inj.mp
    rw [hall,hall,he]
  · intro i j _ hj z hz
    have h1 : val (f i j) g.W z = val (b i) g.W z + g.D i*j := by
      unfold f Sieve.val; omega
    rw [h1,Nat.cast_add,Nat.cast_mul,exp_log hpos]
    refine ⟨by unfold Sieve.val; have := hb i; omega,?_⟩
    have h2 := mul_le_mul (hd i) hj (Nat.cast_nonneg _) (by positivity)
    linarith [sq_sqrt hx0,hsmall i z hz]
  · intro i z hz
    exact (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans (by linarith [hsmall i z hz])

  · intro z
    change startAt c z + K + 1 = _
    rw [add_assoc]
    apply Nat.eq_of_mul_eq_mul_left (g.dpos c)
    rw [← heq, Sieve.val]
    have h1 : f c (K+1) = g.L c*g.v*q := Int.ofNat_inj.mp ((hall _ _).trans hy)
    rw [h1,W,hm]
    unfold L
    ring

namespace Sheet
variable {ι : Type} [Fintype ι] {g : Grid A P K H R t₀ t β} (s : Sheet g ι)

theorem safe (h : Safe g) (x : ι) : Safe (s.atRow x) :=
  ⟨⟨h.high,h.modulus,h.shifts,h.room,h.level⟩,h.root,h.length,h.large,h.price,h.budget⟩

theorem sample (h : Safe g) (hbig : 3 ≤ exp (log P.X/300)) (c : g.I) :
    ∃ (S : Finset ℕ) (d : ∀ x, Draw (s.atRow x) c) (Q : ℕ → ℕ),
    (∀ x, (d x).S = S) ∧ (∀ x z, (d x).m c z+K+1 = g.a*s.v x*Q z) := by
  have hx : 0 < P.X := by linarith [h.high]
  obtain ⟨m,q,hm,he,hq⟩ := s.common c
  have h1 : (m:ℝ) ≤ exp (log P.X/300) :=
    (Nat.cast_le.mpr (Nat.le_of_dvd g.tab.t.modpos (he ▸ dvd_mul_left _ _ : m ∣ g.tab.t.W))).trans h.modulus
  have h2 : 3*m*exp (98*log P.X/100) ≤ start P.X :=
    le_trans (by gcongr) (quantities hx h.level hbig).1
  obtain ⟨w,n,hw,hax,hlen,hmax⟩ := CRT.progression (exp_pos _)
    (one_le_exp (by linarith [h.level] : 0 ≤ 98*log P.X/100)) hm h2 q
  have prep (x : ι) := (s.atRow x).basepoint (s.safe h x) hbig c he hax hmax (hq x w hw)
  choose a ha hax' hy hm' using prep
  choose f hf using fun x => prepare (s.atRow x) (s.safe h x) c he (ha x) (hax' x) (hy x) (hm' x)
  let W (p : ι × g.I) := (s.atRow p.1).W
  have he' : Fintype.card (ι × g.I) = g.M := by
    rw [Fintype.card_prod,Fintype.card_fin,s.count]
  obtain ⟨S,hs⟩ := make_many h.level g.mpos he' (w:=W)
    (fun p => (s.atRow p.1).modpos) h.room hlen (fun p => f p.1 p.2)
  choose d hd hz using fun x => hf x S
    ⟨hs.sub,hs.classes,fun _ => (s.atRow x).modpos,fun i => hs.avoids (x,i)⟩
  exact ⟨S,d,fun z => w+m*z,hd,hz⟩

theorem common_good (h : Safe g) (c : g.I) (S : Finset ℕ) (d : ∀ x, Draw (s.atRow x) c)
    (hd : ∀ x, (d x).S = S) (x₀ : ι) :
    ∃ G : Finset ℕ, G ⊆ S ∧ (S.card:ℝ)/2 ≤ G.card ∧ ∀ x, G ⊆ (d x).goodSet := by
  have hx : 0 < P.X := by linarith [h.high]
  have hz : 1 ≤ g.limit := one_le_exp (div_nonneg (by linarith [h.level]) (Draw.cut_pos g).le)
  let I := (univ : Finset ι) ×ˢ Draw.active g
  let v (p : ι × g.I × ℕ) := (s.atRow p.1).W
  let f (p : ι × g.I × ℕ) := (d p.1).a p.2.1 p.2.2
  have hc := (d x₀).col.classes
  rw [hd] at hc
  refine ⟨_,filter_subset _ _,keep_mixed (B:=g.fence) (T:=log P.X) hc (exp_pos _).le v
    (fun p => (s.atRow p.1).modpos) hz I f ?_ ?_ ?_,?_⟩
  · rintro ⟨x,i,j⟩ hp
    obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_product.mp (mem_product.mp hp).2).2
    rw [← hd x]
    exact (d x).bound (s.safe h x) i h1 h2
  · rintro ⟨x,i,j⟩ hp z hz'
    obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_product.mp (mem_product.mp hp).2).2
    rw [← hd x] at hz'
    exact (d x).is_rough (s.safe h x) i h1 h2 hz'
  · rw [card_product,Draw.active,card_product,card_univ,card_univ,
      Fintype.card_fin, Nat.card_Icc,Nat.add_sub_cancel,← mul_assoc,s.count,
      Nat.cast_mul,Nat.cast_add,Nat.cast_one,exp_log hx]
    exact h.price
  · intro x z hmem
    obtain ⟨hs,hc'⟩ := mem_filter.mp hmem
    exact mem_filter.mpr ⟨by rwa [hd],fun p hp => hc' (x,p) (mem_product.mpr ⟨mem_univ _,hp⟩)⟩

end Sheet
end
end E257.Grid
