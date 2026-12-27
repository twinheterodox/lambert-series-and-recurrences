module
public import Patterns.Spread

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

open Layer E257 Finish Real
variable {b : ℕ}

theorem signed_growth (hb : 2 ≤ b) (f : ℕ → ℤ) (C : ℕ) (hf : ∀ n, |f n| ≤ C)
    (hi : (Function.support f).Infinite) (hrat : ∃ q : ℚ, value b f = q) :
    SmallRadix.Growing (Function.support f) := by
  obtain ⟨Q,u,hu⟩ := integral_tails hb hf hrat
  obtain ⟨R,t₀,η,hR,_,hη,hab⟩ := Switch.abundant hb hf hi hu
  obtain ⟨M,hM⟩ := eventually_atTop.1 hab
  obtain ⟨L,hL⟩ := eventually_atTop.1 unit_supply
  intro γ β hg hβ hβ1
  obtain ⟨e,hle,he⟩ := exists_between hβ
  obtain ⟨d,hld,hd⟩ := exists_between hle
  obtain ⟨a,hla,ha⟩ := exists_between hld
  obtain ⟨v,hlv,hv⟩ := exists_between hla
  have hv0 : 0 < v := lt_trans (by have := log_pos (by norm_num : (1:ℝ) < 2); positivity) hlv
  have ha0 := hv0.trans hv
  have he0 := (ha0.trans ha).trans hd
  unfold OnScales
  filter_upwards [rates ha0 ha hd he hβ1 b R C,zones hg he0 he hβ1,
    Box.tables hg hlv ((hv.trans ha).trans hd) (he.trans hβ1),polynomial hv0,
    Box.sep_power hv (by norm_num : (0:ℝ)<2),eventually_ge_atTop (1:ℕ),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_ge_atTop (max M (max L (12/η)))),
    eventually_ge_atTop Q] with K z hz ht hp hs hk hm hQ
  intro X hX B _ hban
  let P := scale γ β K X B
  obtain ⟨w,hsize⟩ := hz X hX B
  have hK : (K:ℝ) ≤ up e K := Nat.cast_le.mpr (le_trans (Nat.le_succ K) (Windows.hK (P:=P) z))
  change max M (max L (12/η)) ≤ (K:ℝ) at hm
  obtain ⟨hm1,hm2⟩ := max_le_iff.mp hm
  obtain ⟨hl,h12⟩ := max_le_iff.mp hm2
  have hZ : (K:ℝ) ≤ P.Z := hK.trans (z.HU.trans (w.Zlarge z))
  have hstart := w.start z (show 12 ≤ η * up e K by
    rw [mul_comm]; exact (div_le_iff₀ hη).mp (h12.trans hK)) hban
    (fun m h => hM m ((hm1.trans hZ).trans h))
  have hrows : K*exp ((K:ℝ)^v) ≤ exp ((K:ℝ)^a) := by
    rw [two_mul] at hs
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith : (K:ℝ) ≤ exp ((K:ℝ)^v))
      (exp_pos _).le) (by rw [← exp_add]; exact exp_le_exp.mpr hs)
  have hstage : (P.s:ℝ) ≤ γ*√(log K) :=
    Nat.floor_le (mul_nonneg hg.le (sqrt_nonneg _))
  exact w.launch z (ht P.s hstage (up e K) (Nat.le_ceil _) R (Windows.hR (P:=P) z)) hrows
    ((Nat.cast_le.mpr hQ).trans (hK.trans z.HU)) hsize hR hban (hL _ (hl.trans hZ))
    hstart hf hu hb

theorem disjoint_independence {ι : Type*} (hb : 2 ≤ b)
    (E : ι → Set ℕ) (hd : Pairwise fun i j => Disjoint (E i) (E j))
    (hi : ∀ i, (E i).Infinite)
    (hl : ∀ i, ∃ r : ℕ, ∀ n ∈ E i, n.primeFactors.card ≤ r) :
    LinearIndependent ℚ (withOne E b) :=
  independent_of_unbounded hb (unbounded_of_growing (signed_growth hb)) E hd hi hl

theorem layer_independence (hb : 2 ≤ b) :
    LinearIndependent ℚ (withOne layer b) :=
  layers_of_unbounded hb (unbounded_of_growing (signed_growth hb))

#print axioms Patterns.signed_growth
#print axioms Patterns.disjoint_independence
#print axioms Patterns.layer_independence

end Patterns
