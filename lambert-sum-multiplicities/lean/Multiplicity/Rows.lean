module
public import Multiplicity.Distribution

@[expose] public section
namespace Multiplicity.Primes
open Finset E257.Sieve Real
noncomputable section

abbrev Row := ℕ × Bool

def rows (h : ℕ) : Finset Row := {1,h} ×ˢ univ
def poly (i : Row) (x : ℕ) : ℕ := i.1 * (if i.2 then x^2 else x)

variable {W J h c p j x y : ℕ} {T : ℝ} {F : Distribution} {i : Row}

theorem poly_mod (i : Row) (hxy : x ≡ y [MOD p]) : poly i x ≡ poly i y [MOD p] := by
  unfold poly
  apply Nat.ModEq.mul_left
  split
  · exact hxy.pow 2
  · exact hxy

theorem row_dvd (hi : i ∈ rows h) : i.1 ∣ h := by
  rcases mem_insert.mp (mem_product.mp hi).1 with hi|hi
  · rw [hi]; exact one_dvd _
  · rw [mem_singleton.mp hi]

theorem rows_card (h : ℕ) : (rows h).card ≤ 4 := by
  rw [rows,card_product,card_univ,Fintype.card_bool]
  exact Nat.mul_le_mul_right 2 card_le_two

def squares (j c p : ℕ) := (range p).filter fun x => p ∣ j + c*x^2

theorem square_bound (hp : p.Prime) (hc : ¬p ∣ c) :
    (squares j c p).card ≤ 2 := by
  let : Fact p.Prime := ⟨hp⟩
  let f := fun a : ℕ => (a : ZMod p)
  have ha : Set.InjOn f ↑(squares j c p) := by
    intro a ha b hb he
    have hm := (ZMod.natCast_eq_natCast_iff a b p).mp he
    simpa [Nat.ModEq,Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp ha).1),
      Nat.mod_eq_of_lt (mem_range.mp (mem_filter.mp hb).1)] using hm
  rcases (squares j c p).eq_empty_or_nonempty with hh|⟨y,hy⟩
  · simp [hh]
  have hs : (squares j c p).image f ⊆ {f y, -f y} := by
    intro a ha
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
    have he := (Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hx).2).trans
      (Nat.modEq_zero_iff_dvd.mpr (mem_filter.mp hy).2).symm
    have hm := Nat.ModEq.cancel_left_of_coprime (hp.coprime_iff_not_dvd.mpr hc).gcd_eq_one
      (Nat.ModEq.add_left_cancel' j he)
    have he' := (ZMod.natCast_eq_natCast_iff _ _ _).mpr hm
    rw [Nat.cast_pow,Nat.cast_pow,sq_eq_sq_iff_eq_or_eq_neg] at he'
    simpa only [mem_insert,mem_singleton] using he'
  rw [← card_image_iff.mpr ha]
  exact (card_le_card hs).trans card_le_two

def bad (h j p : ℕ) :=
  (roots j 1 p ∪ squares j 1 p) ∪ (roots j h p ∪ squares j h p)

theorem bad_card (hp : p.Prime) (hh : ¬p ∣ h) : (bad h j p).card ≤ 6 := by
  have aux (c : ℕ) (hc : ¬p ∣ c) : (roots j c p ∪ squares j c p).card ≤ 3 :=
    (card_union_le _ _).trans (Nat.add_le_add (roots_one hp hc j) (square_bound hp hc))
  exact (card_union_le _ _).trans (Nat.add_le_add (aux 1 hp.not_dvd_one) (aux h hh))

theorem bad_sub : bad h j p ⊆ range p := by
  intro a ha
  simp only [bad,mem_union] at ha
  rcases ha with (h|h)|(h|h) <;> exact (mem_filter.mp h).1

theorem bad_mem (hi : i ∈ rows h) (hp : p.Prime) (hd : p ∣ poly i x+j) :
    x%p ∈ bad h j p := by
  have hm := (poly_mod i (Nat.mod_modEq x p)).add_right j
  have ht := Nat.modEq_zero_iff_dvd.mp (hm.trans (Nat.modEq_zero_iff_dvd.mpr hd))
  rw [add_comm] at ht
  have ha : x%p ∈ roots j i.1 p ∪ squares j i.1 p := by
    unfold poly at ht
    split at ht
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp.pos),ht⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp.pos),ht⟩)
  rcases mem_insert.mp (mem_product.mp hi).1 with h1|h1
  · rw [h1] at ha; exact mem_union_left _ ha
  · rw [mem_singleton.mp h1] at ha; exact mem_union_right _ ha

def bans (T : ℝ) (J W e h : ℕ) : Rules := fun p =>
  ((active T 8 J (W*e) p).biUnion (fun j => bad h j p)).erase 0

theorem bans_zero (e : ℕ) : 0 ∉ bans T J W e h p := notMem_erase _ _

theorem setting (ht : 0 < T) (hJ : 0 < J) (hh : h ∣ W) (F : Distribution) :
    Setting F (bans T J W F.e h) (inclZero (bans T J W F.e h)) W T 8 J := by
  let R := bans T J W F.e h
  have hs (p : ℕ) : R p ⊆ range p := by
    intro a ha
    obtain ⟨_,_,ha⟩ := mem_biUnion.mp (mem_erase.mp ha).2
    exact bad_sub ha
  constructor
  · intro k hk _ p hp
    have hpr := (mem_pool.mp hp).1
    let U := active T 8 J (W*F.e) p
    obtain ⟨hk',hu⟩ := active_size ht (show 0<8 by decide) hJ hp (W*F.e)
    have hm : (R p).card ≤ 6*U.card := by
      refine (card_le_card (erase_subset _ _)).trans (card_biUnion_le.trans ?_)
      have he : (∑ _j ∈ U, 6) = 6*U.card := by simp [mul_comm]
      rw [← he]
      exact sum_le_sum fun j hj => bad_card hpr (fun hd =>
        (mem_filter.mp hj).2.2.2 (hd.trans (hh.trans (dvd_mul_right _ _))))
    refine ⟨insert_subset (mem_range.mpr hpr.pos) (hs p),?_⟩
    change (insert 0 (R p)).card * 2 ≤ p ∧ (insert 0 (R p)).card ≤ 8*k
    rw [card_insert_of_notMem (bans_zero _)]
    have := hpr.two_le
    change U.card ≤ k at hk'
    change 2*8*U.card ≤ p at hu
    change (R p).card ≤ 6*U.card at hm
    change ((R p).card+1)*2 ≤ p ∧ (R p).card+1 ≤ 8*k
    omega
  · exact fun _ _ => subset_insert _ _
  · intro p hp _ b hb
    obtain ⟨hb0,hb'⟩ := mem_erase.mp hb
    obtain ⟨j,hj,_⟩ := mem_biUnion.mp hb'
    have hu := mem_range.mp (hs p hb)
    exact ⟨hu,(hp.coprime_iff_not_dvd.mpr (fun hd => hu.not_ge
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hb0) hd))).symm,hp.coprime_iff_not_dvd.mpr
      (fun hd => (mem_filter.mp hj).2.2.2 (dvd_mul_of_dvd_right hd _))⟩
  · intro p hp
    have hv := model_eq (R:=R) hp (bans_zero _)
    have hp1 : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
    have hu : 0 < unitFactor p := sub_pos.mpr (inv_lt_one_of_one_lt₀ hp1)
    apply (mul_le_mul_iff_left₀ hu).mp
    change prob R p * _ ≤ frac (inclZero R) p * _
    have h₁ : frac (inclZero R) p * (p:ℝ)⁻¹ ≤ (p:ℝ)⁻¹ := by
      apply mul_le_of_le_one_left (by positivity)
      rw [frac,inclZero,div_le_one (by positivity)]
      exact_mod_cast (show (insert 0 (R p)).card ≤ p from by
        simpa using card_le_card (insert_subset (mem_range.mpr hp.pos) (hs p)))
    unfold unitFactor at *
    nlinarith

end
end Multiplicity.Primes
