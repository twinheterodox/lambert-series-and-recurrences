module
public import Patterns.Noise

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

open E257 E257.Grid E257.Grid.Draw Real
variable {P : Scale} {K H R t₀ t b C Q : ℕ} {β : ℝ}
variable {ι : Type} [Fintype ι] {f u : ℕ → ℤ} {w : ι → ℤ}
variable {g : Grid (Function.support f) P K H R t₀ t β}

theorem cofactor {c : g.I} {d : Draw g c} {z q : ℕ} (h : Safe g)
    (hz : z ∈ d.goodSet) (he : d.m c z+K+1 = g.a*g.v*q) :
    freePart P q ∧ Sieve.clean g.fence q ∧ (↑(g.a*g.v*q) : ℝ) ≤ 3*P.X := by
  obtain ⟨hg,hf,hc⟩ := d.good_event h hz c (by omega) (le_refl _)
  have he' := (d.diagonal z).symm.trans he
  rw [← mul_assoc] at he'
  have eq := Nat.eq_of_mul_eq_mul_left (Nat.mul_pos g.seed.pos g.seed.nz) he'
  rw [eq] at hf hc
  refine ⟨hf,hc,le_trans (Nat.cast_le.mpr ?_) hg.size⟩
  rw [← he,Draw.y,d.identity,add_assoc]
  exact Nat.le_mul_of_pos_left _ (g.dpos c)

theorem force (s : g.Sheet ι) (x₀ : ι) (hs : 0 < P.s)
    (h : Safe g) (hd : Delay g) (hbig : 3 ≤ exp (log P.X/300))
    (hw : ∀ x, |w x| = 1) (hf : ∀ m, |f m| ≤ C)
    (hu : Integral b f Q u) (hb : 2 ≤ b) {δ : ℝ} (hδ : 0 ≤ δ)
    (hp : 2*C*(g.M:ℝ)*Draw.price R g.M K*(1+Draw.mass b) < δ)
    (hsize : (Q:ℝ)*(C*(Fintype.card ι:ℝ)*(R*(P.U+1)^P.s) + δ) ≤ exp ((K:ℝ)/8))
    (hmix : ∀ q, freePart P q → Sieve.clean g.fence q →
      (∀ x, (↑(g.a*s.v x*q) : ℝ) ≤ 3*P.X) →
      δ ≤ |(↑(∑ x, w x * contribution f (g.a*s.v x*q) : ℤ):ℝ)|) :
    Witness (Function.support f) P := by
  classical
  by_contra hn
  choose d z q hz he hc using fun c => s.pick h hbig hd hb hδ hp x₀ c
  obtain ⟨code,hcode⟩ := g.encoder hs
  choose p hl hk ho hm using fun x => paths (s.safe h x) code hcode
    (fun c => d c x) z (fun c => hz c x)
  let a : Corners ι P K g.N g.rankCount := ⟨p,x₀,fun _ => w,
    fun x => (hl x).trans (hl x₀).symm,fun x => (hk x).trans (hk x₀).symm,
    fun x => (ho x).trans (ho x₀).symm⟩
  have good (c : g.I) :
      (∑ i ∈ univ.erase c, |a.signal b f i c|) < |a.signal b f c c| ∧
      (∑ i, |a.signal b f i c|) ≤ C*(Fintype.card ι:ℝ)*(R*(P.U+1)^P.s) + δ := by
    have aux x := cofactor (s.safe h x) (d:=d c x) (hz c x) (he c x)
    have hread := hmix (q c) (aux x₀).1 (aux x₀).2.1 (fun x => (aux x).2.2)
    have cap x : (F (Function.support f) ((d c x).m c (z c)+K+1):ℝ) ≤ R*(P.U+1)^P.s := by
      obtain ⟨hg,hf',he'⟩ := (d c x).good_event (s.safe h x) (hz c x) c (by omega) (le_refl _)
      exact (d c x).diag_upper hn (z c) hg hf' he'
    have hi : δ ≤ |(↑(∑ x, w x * contribution f ((d c x).m c (z c) + K + 1) : ℤ):ℝ)| := by
      simp only [he c]
      exact hread
    have ht := control hw hf hu hb c (fun x i => (d c x).m i (z c)) (hc c) hi cap
    have hs' (x : ι) (i j : g.I) : (p x).start i j = (d j x).m i (z j) := hm x i j
    simp only [Corners.signal,a,hs']
    exact ht
  exact hn (a.reject hu hb (by have := g.rank_budget hs; omega) (fun c => (good c).1)
    (fun c => (mul_le_mul_of_nonneg_left (good c).2 (Nat.cast_nonneg _)).trans hsize)
    (size_bound hb hs g))

#print axioms Patterns.force

end Patterns
