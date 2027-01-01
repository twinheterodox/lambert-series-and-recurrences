module
public import LargeBases
public import Multiplicity.Near
public import Multiplicity.Supply

@[expose] public section
namespace Multiplicity
open Finset LargeBases Filter
open scoped Classical
noncomputable section

/-- Convergence, strict dominance over the entire later tail, and uniqueness. -/
theorem dominance (b : ℕ) (hb : 2 ≤ b) :
    (∀ M : ℕ, ∀ f : ℕ → ℕ, (∀ i, f i ≤ M) →
      Summable (fun i : ℕ => (f i:ℝ) / ((b:ℝ)^i - 1))) ∧
    (∀ f : ℕ → ℕ, (∀ i, f i < b) → ∀ n > 0,
      (∑' j : ℕ, (f (n+(j+1)):ℝ) * w b (n+(j+1))) < w b n) ∧
    (∀ x f g, Represents b x f → Represents b x g → f = g) := by
  refine ⟨fun M => convergence b M hb, ?_, fun _ _ _ => unique hb⟩
  intro f hf n hn
  rw [(after hb hf n).tsum_eq]
  exact (gap hb hf hn).2

/-- The stated exceptional numerators are impossible even without a support condition. -/
theorem exclusions (b m k : ℕ) (hb : 4 ≤ b) (hm : 1 ≤ m) (hk : 1 ≤ k) (hlt : k < b)
    (f : ℕ → ℕ) (hf : ∀ i, f i < b) :
    value f b ≠ (k:ℝ)*((b:ℝ)^(m+1)+1)/(b:ℝ)^(2*m+2) := by
  rw [show 2*m+2 = 2*(m+1) by omega]
  exact missing hb (show 2 ≤ m+1 by omega) hk hlt hf

/-- Theorem 1. The two grids, with the exact number of absent numerators. -/
theorem grid_theorem (bv : Primes.Maynard) :
    ∀ᶠ b : ℕ in atTop, ∀ m ≥ 1, CoarseGrid b m ∧ FineGrid b m ∧
      ((Icc 1 (b^(m+2))).filter (fun a : ℕ =>
        ¬ ∃ f, Represents b (a/(b:ℝ)^(2*m+2)) f)).card = b-1 := by
  obtain ⟨K,hK⟩ := Primes.supply Primes.dyadic bv
  filter_upwards [eventually_ge_atTop 4,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop (2*K))] with b hb hk
  intro m hm
  obtain ⟨hc,hf⟩ := grids hb hk hK hm
  refine ⟨hc,hf,?_⟩
  have eq : ((Icc 1 (b^(m+2))).filter (fun a : ℕ =>
      ¬ ∃ f, Represents b (a/(b:ℝ)^(2*m+2)) f)) =
      (Ico 1 b).image (fun k => k*(b^(m+1)+1)) := by
    ext a
    rw [mem_filter,mem_Icc,mem_image]
    constructor
    · rintro ⟨⟨ha,ha'⟩,hne⟩
      by_contra h
      apply hne
      apply ((hf a ha ha').mpr ?_).exists
      rintro ⟨k,hk₀,hk₁,rfl⟩
      exact h ⟨k,mem_Ico.mpr ⟨hk₀,hk₁⟩,rfl⟩
    rintro ⟨k,hk',rfl⟩
    obtain ⟨hk₀,hk₁⟩ := mem_Ico.mp hk'
    constructor
    · refine ⟨Nat.succ_le_of_lt (by positivity),?_⟩
      have hpow : b ≤ b^(m+1) := by
        simpa using pow_le_pow_right₀ (show 1 ≤ b by omega) (show 1 ≤ m+1 by omega)
      rw [pow_succ b (m+1)]
      nlinarith [Nat.mul_le_mul_right (b^(m+1)) (show k+1 ≤ b from hk₁)]
    rintro ⟨f,hf'⟩
    have he := hf'.2.2.2
    push_cast at he
    exact exclusions b m k hb hm hk₀ hk₁ f hf'.2.1 he
  rw [eq,card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_right (by positivity) h),
    Nat.card_Ico]

/-- The additive bound of Theorem 2 for the least feasible copy limit. -/
theorem minimum_copies (bv : Primes.Maynard) :
    ∃ C : ℕ, ∀ᶠ b : ℕ in atTop, Affordable b (b-1) ∧
      ∃ M, IsLeast {x | Affordable b x} M ∧ b-C ≤ M ∧ M ≤ b-1 := by
  obtain ⟨C,hC⟩ := Lower.lower bv
  obtain ⟨K,hK⟩ := Primes.supply Primes.dyadic bv
  refine ⟨C,?_⟩
  filter_upwards [eventually_ge_atTop 4,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop (2*K))] with b hb hk
  have hu := upper hb hk hK
  have hex : ∃ M, Affordable b M := ⟨_,hu⟩
  refine ⟨hu,Nat.find hex,⟨Nat.find_spec hex,fun _ hx => Nat.find_min' hex hx⟩,?_,
    Nat.find_min' hex hu⟩
  obtain ⟨f,_,hf,hi,hr⟩ := Nat.find_spec hex
  exact Nat.sub_le_iff_le_add.mpr (hC b _ (by omega) f ⟨by omega,hf,hi,hr⟩)

/-- The unique common sign rule and affine digits on every fixed power window, uniformly in m. -/
theorem digit_rule (bv : Primes.Maynard) :
    (∀ m ≥ 1, ∃! u, Rule m u) ∧
    ∀ k : ℕ, ∀ᶠ b : ℕ in atTop, ∀ m ≥ 1,
      (∃! f, Represents b (1/(b:ℝ)^m) f) ∧
      ∀ u, Rule m u → Formula b m (b^k) u := by
  obtain ⟨K,hK⟩ := Primes.supply Primes.dyadic bv
  refine ⟨fun _ => words hK,?_⟩
  intro k
  filter_upwards [eventually_ge_atTop 4,uniform hK k,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop (2*K))] with b hb hn hk
  intro m hm
  obtain ⟨f,hf⟩ := endpoint hb hk hK hm
  refine ⟨⟨f,hf.rep,fun _ hg => unique (by omega) hg hf.rep⟩,?_⟩
  intro u hu
  obtain ⟨v,hv,hform⟩ := hn m hm
  rwa [(words hK hm).unique hu hv]

end
end Multiplicity
