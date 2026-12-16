module

public import CoprimeSums.Twins
public import CoprimeSums.Original

@[expose] public section
noncomputable section
namespace CoprimeSums
open Finset

open Real IntermediateField
open scoped Classical goldenRatio

def realView : K →+* ℂ := Complex.ofRealHom.comp K.val.toRingHom

def gold : K := (1 + AdjoinSimple.gen ℚ (√5 : ℝ))/2

theorem realView_apply (a : K) : realView a = ((a : ℝ) : ℂ) := rfl

theorem gold_val : (gold : ℝ) = φ := by
  change K.val ((1 + AdjoinSimple.gen ℚ (√5 : ℝ))/2) = _
  rw [map_div₀,map_add,map_one,map_ofNat]
  rfl

theorem golden_base : Base realView gold := by
  have he : gold^2 = gold+1 := by
    apply K.val.injective
    simp only [map_pow,map_add,map_one,show K.val.toRingHom gold = φ from gold_val,goldenRatio_sq]
  constructor
  · refine ⟨Real.fibRec.charPoly, Real.fibRec.charPoly_monic,?_⟩
    rw [fibRec_charPoly_eq]
    simp [he]
  · rw [realView_apply,gold_val,Complex.norm_real,Real.norm_eq_abs,abs_of_pos goldenRatio_pos]
    exact one_lt_goldenRatio
  intro τ
  have ht : τ gold ^ 2 = τ gold + 1 := by
    simpa only [map_pow,map_add,map_one] using congrArg τ he
  have hg : realView gold ^ 2 = realView gold + 1 := by
    simpa only [map_pow,map_add,map_one] using congrArg realView he
  have hk : (τ gold-realView gold)*(τ gold+realView gold-1) = 0 := by
    linear_combination ht - hg
  rcases mul_eq_zero.mp hk with h|h
  · right; left
    apply at_generator
    have hx : AdjoinSimple.gen ℚ (√5 : ℝ) = 2*gold-1 := by unfold gold; ring
    rw [hx,map_sub,map_mul,map_ofNat,map_one,map_sub,map_mul,map_ofNat,map_one,sub_eq_zero.mp h]
  · left
    have hv : τ gold = (ψ : ℂ) := by
      rw [←one_sub_goldenConj,Complex.ofReal_sub,Complex.ofReal_one,←gold_val,←realView_apply]
      linear_combination h
    rw [hv,Complex.norm_real,Real.norm_eq_abs,abs_of_neg goldenConj_neg]
    linarith only [neg_one_lt_goldenConj]

theorem golden_field : NumberField K := by
  have h : IsIntegral ℚ (√5 : ℝ) := by
    apply IsIntegral.of_pow (n := 2) (by norm_num)
    rw [Real.sq_sqrt (by norm_num)]
    exact_mod_cast (isIntegral_natCast (R := ℚ) (B := ℝ) 5)
  let := adjoin.finiteDimensional h
  exact NumberField.mk

theorem golden_input {S : Set ℕ} (hs : S.Pairwise Nat.Coprime) :
    periodicInput (oddPart S) := by
  intro a b hab
  let := golden_field
  let A (n : ℕ) : K := ⟨a n,(hab.1 n).1⟩
  let B (n : ℕ) : K := ⟨b n,(hab.1 n).2⟩
  have hfin : (Set.range fun n => (A n,B n)).Finite := by
    refine Set.Finite.of_injOn (f := fun p : K × K => ((p.1 : ℝ),(p.2 : ℝ))) ?_ ?_ hab.2
    · rintro _ ⟨n,rfl⟩; exact ⟨n,rfl⟩
    · intro p _ q _ he
      exact Prod.ext (Subtype.ext (congrArg Prod.fst he)) (Subtype.ext (congrArg Prod.snd he))
  have eq (n : ℕ) : realView (four gold (A n) (B n) n) = (kernel (φ⁻¹^n) (a n) (b n) : ℂ) := by
    rw [realView_apply]
    apply congrArg Complex.ofReal
    change K.val (four gold (A n) (B n) n) = _
    simp only [four,map_div₀,map_add,map_sub,map_mul,map_one,map_inv₀,map_pow,
      show K.val gold = φ from gold_val]
    rfl
  have he : (fun n => if n ∈ oddPart S then realView (four gold (A n) (B n) n) else 0) =
      (fun n => (expanded (oddPart S) a b n : ℂ)) := by
    ext1 n
    by_cases hn : n ∈ oddPart S <;> simp [eq,expanded,hn]
  have ht : {n ∈ oddPart S | A n ≠ 0 ∨ B n ≠ 0} = active (oddPart S) a b := by
    ext n
    have ha : A n = 0 ↔ a n = 0 := ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    have hb : B n = 0 ↔ b n = 0 := ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    simp only [active,Set.mem_ofPred_eq,ne_eq,ha,hb]
  have hk (x : ℝ) : (x : ℂ) ∈ Set.range realView ↔ x ∈ K := by
    constructor
    · rintro ⟨z,hz⟩
      rw [realView_apply,Complex.ofReal_inj] at hz
      exact hz ▸ z.property
    · exact fun h => ⟨⟨x,h⟩,rfl⟩
  have h := twins golden_base (S := oddPart S) (fun _ hn => hn.2.pos)
    (hs.mono (fun _ hn => hn.1)) hfin
  rw [he,Complex.summable_ofReal,←Complex.ofReal_tsum,hk,ht] at h
  exact h
end CoprimeSums
