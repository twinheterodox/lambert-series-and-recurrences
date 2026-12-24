module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

@[expose] public section
namespace LambertVariation
open Finset

/-- An input T lists the coordinates set to one. M lists the distinct monomial supports. -/
def bit (M : Finset (Finset ℕ)) (T : Finset ℕ) : ℤ :=
  if Even (M.filter (· ⊆ T)).card then 0 else 1

def weight (M : Finset (Finset ℕ)) (E : Finset ℕ) : ℤ :=
  ∑ T ∈ E.powerset, bit M T

/-- The free coordinates are U and the fixed ones are B. -/
def face (M : Finset (Finset ℕ)) (U B : Finset ℕ) : ℤ :=
  ∑ T ∈ U.powerset, bit M (T ∪ B)

-- Proofs

theorem completions (E S : Finset ℕ) (h : S ⊆ E) :
    (E.powerset.filter (S ⊆ ·)).card = 2^(E \ S).card := by
  rw [← card_powerset]
  apply card_bij' (fun T _ => T \ S) (fun T _ => T ∪ S)
  · intro T hT
    have ht := mem_powerset.mp (mem_filter.mp hT).1
    exact mem_powerset.mpr (sdiff_subset_sdiff ht (Subset.refl _))
  · intro T hT
    exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset
      ((mem_powerset.mp hT).trans sdiff_subset) h),subset_union_right⟩
  · intro T hT
    exact sdiff_union_of_subset (mem_filter.mp hT).2
  · intro T hT
    have ht := mem_powerset.mp hT
    ext x
    simp only [mem_sdiff,mem_union]
    exact ⟨fun ⟨u,v⟩ => u.resolve_right v,fun u => ⟨Or.inl u,(mem_sdiff.mp (ht u)).2⟩⟩

private def factor (T S : Finset ℕ) : ℤ := if S ⊆ T then -2 else 0

private theorem sign (M : Finset (Finset ℕ)) (T : Finset ℕ) :
    1 - 2 * bit M T = ∏ S ∈ M, (1 + factor T S) := by
  have h : (∏ S ∈ M, (1 + factor T S)) = ∏ _S ∈ M.filter (· ⊆ T), (-1:ℤ) := by
    rw [prod_filter]
    apply prod_congr rfl
    intro S _
    by_cases h : S ⊆ T <;> simp [factor,h]
  rw [h, prod_const]
  unfold bit
  split
  · rename_i e; rw [e.neg_one_pow]; norm_num
  · rename_i e; rw [(Nat.not_even_iff_odd.mp e).neg_one_pow]; norm_num

private theorem contribution (E : Finset ℕ) (F : Finset (Finset ℕ))
    (h : F.biUnion id ⊆ E) :
    (∑ T ∈ E.powerset, ∏ S ∈ F, factor T S) =
      (-2:ℤ)^F.card * 2^(E \ F.biUnion id).card := by
  have localEq (T : Finset ℕ) :
      (∏ S ∈ F, factor T S) = if F.biUnion id ⊆ T then (-2:ℤ)^F.card else 0 := by
    unfold factor
    simp only [prod_ite_zero, prod_const, biUnion_subset, id_eq]
  simp_rw [localEq]
  rw [← sum_filter,sum_const,nsmul_eq_mul,completions E _ h]
  push_cast
  exact mul_comm _ _

-- Target
/-- A support-sensitive cover, with the joint bound on size and missed coordinates. -/
theorem covering (E : Finset ℕ) (M : Finset (Finset ℕ)) (hm : M ⊆ E.powerset)
    (j : ℕ) (hw : ¬ (2:ℤ)^j ∣ weight M E) :
    ∃ F ⊆ M, F.Nonempty ∧ F.card + (E \ F.biUnion id).card ≤ j := by
  by_contra h
  have hsum : (∑ T ∈ E.powerset, (1 - 2 * bit M T)) =
      ∑ F ∈ M.powerset, (-2:ℤ)^F.card * 2^(E \ F.biUnion id).card := by
    simp_rw [sign, prod_one_add]
    rw [sum_comm]
    apply sum_congr rfl
    intro F hF
    exact contribution E F (biUnion_subset.mpr fun _ hS =>
      mem_powerset.mp (hm (mem_powerset.mp hF hS)))
  let f := fun F : Finset (Finset ℕ) => (-2:ℤ)^F.card * 2^(E \ F.biUnion id).card
  have hdiv : (2:ℤ)^(j+1) ∣ ∑ F ∈ M.powerset.erase ∅, f F := by
    apply dvd_sum
    intro F hF
    obtain ⟨hne,hF⟩ := mem_erase.mp hF
    have hlarge : j+1 ≤ F.card + (E \ F.biUnion id).card :=
      Nat.lt_of_not_ge fun hle => h ⟨F,mem_powerset.mp hF,nonempty_iff_ne_empty.mpr hne,hle⟩
    apply dvd_trans (pow_dvd_pow (2:ℤ) hlarge)
    unfold f
    rw [neg_pow, mul_assoc, ← pow_add]
    exact dvd_mul_left _ _
  change (∑ T ∈ E.powerset, (1 - 2 * bit M T)) = ∑ F ∈ M.powerset, f F at hsum
  rw [sum_sub_distrib, ← mul_sum, ← weight, sum_const, nsmul_eq_mul, mul_one,
      card_powerset, ← add_sum_erase _ f (show ∅ ∈ M.powerset by simp)] at hsum
  have hzero : f ∅ = (2:ℤ)^E.card := by simp [f]
  rw [hzero] at hsum
  push_cast at hsum
  obtain ⟨q,hq⟩ := hdiv
  rw [hq,pow_succ] at hsum
  apply hw
  use -q
  linarith

private theorem odd_support {M : Finset (Finset ℕ)} {S : Finset ℕ} (hs : S ∈ M) :
    ¬ (2:ℤ) ∣ weight M S := by
  let f := fun T : Finset ℕ => ((M.filter (· ⊆ T)).card : ℤ)
  have diff : (2:ℤ) ∣ ∑ T ∈ S.powerset, (f T - bit M T) := by
    apply dvd_sum
    intro T _
    unfold f bit
    split
    · rename_i h
      obtain ⟨k,hk⟩ := h
      rw [hk]; push_cast; exact ⟨k, by ring⟩
    · rename_i h
      obtain ⟨k,hk⟩ := Nat.not_even_iff_odd.mp h
      rw [hk]; push_cast; exact ⟨k, by ring⟩
  rw [sum_sub_distrib, ← weight] at diff
  let g := fun R : Finset ℕ => ∑ T ∈ S.powerset, if R ⊆ T then (1:ℤ) else 0
  have eq : ∑ T ∈ S.powerset, f T = ∑ R ∈ M, g R := by
    unfold g
    rw [sum_comm]
    simp only [sum_boole,f]
  have here : g S = 1 := by
    unfold g
    rw [sum_boole,completions S S (Subset.refl _)]
    simp
  have other : (2:ℤ) ∣ ∑ R ∈ M.erase S, g R := by
    apply dvd_sum
    intro R hR
    have hne := (mem_erase.mp hR).1
    unfold g
    by_cases h : R ⊆ S
    · rw [sum_boole,completions S R h]
      push_cast
      apply dvd_pow_self
      have hh := card_lt_card (show R ⊂ S from ⟨h,fun a => hne (Subset.antisymm h a)⟩)
      rw [card_sdiff_of_subset h];omega
    · rw [sum_eq_zero]
      · exact dvd_zero _
      intro T ht
      exact ite_eq_right (fun hh => h (hh.trans (mem_powerset.mp ht)))
  rw [eq, ← add_sum_erase M g hs, here] at diff
  intro he
  have bad := dvd_sub (dvd_add diff he) other
  simp at bad

private theorem split_face (M : Finset (Finset ℕ)) (U B : Finset ℕ)
    (i : ℕ) (hi : i ∉ U) :
    face M (insert i U) B = face M U B + face M U (insert i B) := by
  unfold face
  rw [powerset_insert, sum_union]
  · congr 1
    rw [sum_image]
    · apply sum_congr rfl
      intro T _
      rw [insert_union, union_insert]
    intro A hA C hC eq
    have ha : i ∉ A := fun h => hi (mem_powerset.mp hA h)
    have hc : i ∉ C := fun h => hi (mem_powerset.mp hC h)
    simpa [ha,hc] using congrArg (fun s : Finset ℕ => s.erase i) eq
  · apply disjoint_left.mpr
    intro T ht ht'
    obtain ⟨R,_,rfl⟩ := mem_image.mp ht'
    exact hi (mem_powerset.mp ht (mem_insert_self i R))

private theorem descend (M : Finset (Finset ℕ)) (k : ℕ) (U B : Finset ℕ)
    (hd : Disjoint U B) (h : ¬ (2:ℤ) ∣ face M U B) (hk : k ≤ U.card) :
    ∃ V C : Finset ℕ, V ∪ C ⊆ U ∪ B ∧ Disjoint V C ∧ V.card = k ∧ ¬ (2:ℤ) ∣ face M V C := by
  induction U using Finset.induction_on generalizing B with
  | empty => exact ⟨∅,B,Subset.refl _,hd,by simpa using (Nat.eq_zero_of_le_zero hk).symm,h⟩
  | @insert i U hi ih =>
    by_cases eq : (insert i U).card = k
    · exact ⟨_,B,Subset.refl _,hd,eq,h⟩
    have hle : k ≤ U.card := by rw [card_insert_of_notMem hi] at hk eq; omega
    rw [split_face M U B i hi] at h
    have hdis := disjoint_of_subset_left (subset_insert i U) hd
    by_cases ht : (2:ℤ) ∣ face M U B
    · have hh : Disjoint U (insert i B) := by
        rw [disjoint_insert_right];exact ⟨hi,hdis⟩
      rw [insert_union,← union_insert]
      exact ih _ hh (fun he => h (dvd_add ht he)) hle
    obtain ⟨V,C,hsub,hv,hc,hodd⟩ := ih B hdis ht hle
    exact ⟨V,C,hsub.trans (union_subset_union (subset_insert i U) (Subset.refl B)),hv,hc,hodd⟩

-- Target
/-- A cube of at least jk coordinates and weight nonzero modulo 2^j has an odd k-face. -/
theorem odd_face (E : Finset ℕ) (M : Finset (Finset ℕ)) (hm : M ⊆ E.powerset)
    (j k : ℕ) (hk : 0 < k) (hsize : j*k ≤ E.card) (hw : ¬ (2:ℤ)^j ∣ weight M E) :
    ∃ U B : Finset ℕ, U ∪ B ⊆ E ∧ Disjoint U B ∧ U.card = k ∧ ¬ (2:ℤ) ∣ face M U B := by
  obtain ⟨F,hF,hne,hcost⟩ := covering E M hm j hw
  have hsub : F.biUnion id ⊆ E := biUnion_subset.mpr fun _ hS => mem_powerset.mp (hm (hF hS))
  have hbig : ∃ S ∈ F, k ≤ S.card := by
    by_contra! small
    have hbound : (F.biUnion id).card ≤ F.card*(k-1) := by
      apply card_biUnion_le.trans
      calc
        _ ≤ ∑ _ ∈ F, (k-1) := sum_le_sum fun S hs => by simp only [id_eq]; have := small S hs; omega
        _ = _ := by simp
    have hp := card_pos.mpr hne
    have hEq := card_sdiff_add_card_eq_card hsub
    have hj : F.card ≤ j := by omega
    have h1 := Nat.mul_le_mul_right (k-1) hj
    have h2 := hbound.trans h1
    rw [Nat.mul_sub, Nat.mul_one] at h2
    have hjk := Nat.le_mul_of_pos_right j hk
    omega
  obtain ⟨S,hS,hkS⟩ := hbig
  have ho : ¬ (2:ℤ) ∣ face M S ∅ := by simpa [face,weight] using odd_support (hF hS)
  obtain ⟨U,B,hub,hd,hk',hodd⟩ := descend M k S ∅ (by simp) ho hkS
  rw [union_empty] at hub
  exact ⟨U,B,hub.trans (mem_powerset.mp (hm (hF hS))),hd,hk',hodd⟩

end LambertVariation
