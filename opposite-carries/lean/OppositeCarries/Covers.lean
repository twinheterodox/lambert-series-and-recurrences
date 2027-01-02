module
public import OppositeCarries.Growth
public import OppositeCarries.Live

@[expose] public section

namespace OppositeCarries
open Finset Filter
open scoped Classical Topology
noncomputable section

abbrev Prefix (m : ℕ) := Fin m → ℕ

def word (m : ℕ) (e : Row) : Prefix m := fun i => e (i.val+3)

def MsgCover (b D m : ℕ) (x : ℝ) (s : Finset (Prefix m)) :=
  ∀ a, Valid D a → value a b ∈ Set.Icc x (x+scale b m) → word m (read b a) ∈ s

def RealCover (b D m : ℕ) (e : Row) (s : Finset ℝ) :=
  ∀ a, Valid D a → word m (read b a) = word m e →
    ∃ y ∈ s, value a b ∈ Set.Icc y (y+scale b m)

variable {b D m r : ℕ} {x : ℝ} {a e : Row}

lemma margin_max (hb : 2 ≤ b) (ha : Valid (b^2-1) a) (m : ℕ) :
    (leftSum b a (m+2):ℝ) ≤ (b:ℝ)^(m+2)*value a b ∧
    (b:ℝ)^(m+2)*value a b ≤ leftSum b a (m+2) + ((m:ℝ)+4)*b^2 := by
  have h := margin hb ha (m+2)
  rw [Nat.cast_sub (by nlinarith : 1 ≤ b^2)] at h
  push_cast at h
  exact ⟨h.1,by linarith [h.2]⟩

def firstSlot (b m : ℕ) (x : ℝ) :=
  ⌊(b:ℝ)^(m+2)*x-((m:ℝ)+4)*b^2⌋₊

lemma slot_left (hb : 2 ≤ b) (ha : Valid (b^2-1) a)
    (hx : value a b ∈ Set.Icc x (x+scale b m)) :
    ∃ j < marginSlots b m, leftSum b a (m+2) = firstSlot b m x + j := by
  have hp : (0:ℝ) < b := by linarith [one_lt hb]
  have hpow : (b:ℝ)^(m+2)*scale b m = (b:ℝ)^2 := by
    rw [scale,pow_add]
    field_simp
  obtain ⟨hl,hu⟩ := margin_max hb ha m
  have ht := mul_le_mul_of_nonneg_left hx.1 (by positivity : (0:ℝ) ≤ (b:ℝ)^(m+2))
  have ht' := mul_le_mul_of_nonneg_left hx.2 (by positivity : (0:ℝ) ≤ (b:ℝ)^(m+2))
  rw [mul_add,hpow] at ht'
  have hj : firstSlot b m x ≤ leftSum b a (m+2) := Nat.floor_le_of_le (by linarith)
  have hj' : leftSum b a (m+2) < firstSlot b m x + marginSlots b m := by
    have hf := Nat.lt_floor_add_one ((b:ℝ)^(m+2)*x-((m:ℝ)+4)*b^2)
    unfold firstSlot marginSlots
    suffices (leftSum b a (m+2):ℝ) <
        (⌊(b:ℝ)^(m+2)*x-((m:ℝ)+4)*b^2⌋₊:ℝ) + ((m:ℝ)+6)*b^2 by exact_mod_cast this
    nlinarith [one_lt hb]
  exact ⟨leftSum b a (m+2)-firstSlot b m x,by omega,by omega⟩

lemma msg_cover (hb : 2 ≤ b) (hd : D < b^2) (hr : 0 < r) (m : ℕ) (x : ℝ) :
    ∃ s, MsgCover b D m x s ∧ #s ≤ budget true b m r := by
  choose s hs hh using fun j : ℕ => fixed_cover hb hr true (m+2)
    (fun i => (firstSlot b m x + j) / b^(m+2-i) % b)
  refine ⟨((range (marginSlots b m)).biUnion s).image (fun u => word m (read b u)),?_,
    card_image_le.trans (card_biUnion_le.trans ((sum_le_sum (fun j _ => hs j)).trans ?_))⟩
  · intro a ha hx
    have h := ha.more (show D ≤ b^2-1 by omega)
    obtain ⟨j,hj,he⟩ := slot_left hb h hx
    obtain ⟨u,hu,_,hp⟩ := hh j a h (by intro i _ _; simp [out,he])
    exact mem_image.mpr ⟨u,mem_biUnion.mpr ⟨j,mem_range.mpr hj,hu⟩,
      funext fun i => hp (i.val+3) (by omega)⟩
  · simp [budget]

def center (b m : ℕ) (u : Row) (j : ℕ) : ℝ :=
  ((leftSum b u (m+2):ℝ)+j)/(b:ℝ)^(m+2)

lemma slot_right (hb : 2 ≤ b) (ha : Valid (b^2-1) a) (m : ℕ) :
    ∃ j < marginSlots b m,
      value a b ∈ Set.Icc (center b m a j) (center b m a j + scale b m) := by
  have hp : (0:ℝ) < b := by linarith [one_lt hb]
  obtain ⟨hl,hu⟩ := margin_max hb ha m
  let t := (b:ℝ)^(m+2)*value a b - leftSum b a (m+2)
  have hj := Nat.floor_le (by unfold t; linarith : 0 ≤ t)
  have hj' := Nat.lt_floor_add_one t
  unfold t at hj hj'
  refine ⟨⌊t⌋₊,?_,(div_le_iff₀ (by positivity)).mpr (by linarith),?_⟩
  · unfold marginSlots
    suffices (⌊t⌋₊:ℝ) < ((m:ℝ)+6)*b^2 by exact_mod_cast this
    unfold t
    nlinarith
  · refine le_trans ?_ (add_le_add_right (scale_anti hb (show m ≤ m+2 by omega)) _)
    rw [center,scale,← add_div,le_div_iff₀ (by positivity)]
    unfold t
    linarith

lemma real_cover (hb : 2 ≤ b) (hd : D < b^2) (hr : 0 < r) (m : ℕ) (he : Message b e) :
    ∃ s, RealCover b D m e s ∧ #s ≤ budget false b m r := by
  obtain ⟨s,hs,hh⟩ := fixed_cover hb hr false (m+2) e
  refine ⟨((range (marginSlots b m)) ×ˢ s).image (fun p => center b m p.2 p.1),?_,
    card_image_le.trans ?_⟩
  · intro a ha heq
    have h := ha.more (show D ≤ b^2-1 by omega)
    have hx : ∀ i, 0 < i → i ≤ m+2 → out false b (m+2) a i = e i := by
      intro i _ hi
      change read b a i = _
      by_cases ht : i < 3
      · exact ((read_message hb ha).start i ht).trans (he.start i ht).symm
      have hz := congrFun heq (⟨i-3,by omega⟩ : Fin m)
      simpa [word,show i-3+3=i by omega] using hz
    obtain ⟨u,hu,hl,_⟩ := hh a h hx
    obtain ⟨j,hj,hv⟩ := slot_right hb h m
    refine ⟨center b m u j,mem_image.mpr ⟨(j,u),mem_product.mpr ⟨mem_range.mpr hj,hu⟩,rfl⟩,?_⟩
    simpa only [center,hl] using hv
  · rw [card_product,card_range]
    exact Nat.mul_le_mul_left _ hs

theorem uniform_bounds (hb : 2 ≤ b) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ D < b^2, ∀ m ≥ 1,
      (∀ x, ∃ s, MsgCover b D m x s ∧ (#s:ℝ) ≤ C * growth b m) ∧
      (∀ e, Message b e → ∃ s, RealCover b D m e s ∧ (#s:ℝ) ≤ C * growth b m) := by
  obtain ⟨r,hr,C,hC,h⟩ := budget_bound hb
  refine ⟨C,hC,fun D hd m hm => ⟨fun x => ?_,fun e he => ?_⟩⟩
  · obtain ⟨s,hs,ht⟩ := msg_cover hb hd hr m x
    exact ⟨s,hs,(Nat.cast_le.mpr ht).trans (h m hm true)⟩
  · obtain ⟨s,hs,ht⟩ := real_cover hb hd hr m he
    exact ⟨s,hs,(Nat.cast_le.mpr ht).trans (h m hm false)⟩

end
end OppositeCarries
