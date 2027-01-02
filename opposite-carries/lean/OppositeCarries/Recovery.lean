module
public import OppositeCarries.Replay

@[expose] public section

namespace OppositeCarries
open Finset Filter
open scoped Classical Topology
noncomputable section

variable {b r N p d i j q : ℕ} {a a' : Row} {rev : Bool}

def Recovered (_N : ℕ) (a a' : Row) (q : ℕ) : Prop :=
  ∀ p d, Factor p → p*d = q → a d = a' d

def Prior (rev : Bool) (N : ℕ) (a a' : Row) (q : ℕ) : Prop :=
  ∀ i, Band N 1 i → rank rev N i < rank rev N q → Recovered N a a' i

lemma Band.outer (hi : Band N 1 i) : 0 < i ∧ i ≤ N ∧ N/2 < i := by
  unfold Band at hi
  omega

lemma sum_mod (s : Finset ℕ) (he : ∀ d ∈ s, a d ≡ a' d [MOD b]) :
    ∑ d ∈ s, a d ≡ ∑ d ∈ s, a' d [MOD b] := by
  induction s using Finset.induction_on with
  | empty => exact Nat.ModEq.refl _
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (he i (mem_insert_self _ _)).add (ih fun j hj => he j (mem_insert_of_mem hj))

lemma band_shift (hp : Factor p) (hi : Band N p i) : Band N 1 (p*i) := by
  rcases hp with rfl|rfl|rfl <;> unfold Band at * <;> omega

lemma rank_shift (hp : Factor p) (hj : Band N p j) (hd : Band N p d)
    (hr : rank rev N j < rank rev N d) :
    rank rev N (p*j) + 2 ≤ rank rev N (p*d) := by
  cases rev <;> rcases hp with rfl|rfl|rfl <;> simp only [Band,rank,↓reduceIte,Bool.false_eq_true] at * <;> omega

lemma target_rank (rev : Bool) (s : Slot N) :
    rank rev N (target rev s) = rank rev N (imageAt s) + 1 ∧
    enter rev (target rev s) = leave rev (imageAt s) := by
  have := image_range s
  cases rev <;> simp [rank,enter,leave,target] ; omega

namespace Recorded
variable (h : Recorded rev b N r a a')
include h

lemma high_outer (hi : Band N 1 i) : a i/b = a' i/b := by
  obtain ⟨_,h₁,h₂⟩ := hi.outer
  exact h.retained _ h₁ fun s => by have := source_small s; omega

lemma low_source (hq : Prior rev N a a' q) (hp : Factor p) (hd : Band N p d)
    (ht : rank rev N (p*d) ≤ rank rev N q + 1) : a d ≡ a' d [MOD b] := by
  have hbd : 0 < d ∧ d ≤ N := ⟨Nat.zero_lt_of_lt hd.1,hd.2.trans (Nat.div_le_self _ _)⟩
  refine h.toPair.low hbd.1 hbd.2 (congrArg (· % b) (h.source_proper hp hd)) ?_
  apply h.toPair.sweep (Nat.div_le_self _ _) (h.band_entry (p:=p) (by unfold Factor at hp; omega))
    hd.1 hd.2
  intro j hj hj' hr
  have hjb : Band N p j := ⟨hj,hj'⟩
  have ht' := rank_shift hp hjb hd hr
  have he := hq _ (band_shift hp hjb) (by omega) p j hp rfl
  exact ⟨h.source_proper hp hjb,congrArg (· / b) he⟩

lemma outer_mod (hq : Prior rev N a a' q) (hi : Band N 1 i)
    (ht : rank rev N i ≤ rank rev N q + 1) :
    proper a i ≡ proper a' i [MOD b] := by
  apply sum_mod
  intro j hj
  rcases factors hj hi (.inl rfl) with hs|hs|⟨_,p,hp,rfl⟩
  · exact congrArg (· % b) (h.below hs)
  · exact congrArg (· % b) (h.fourth hs)
  · exact h.low_source hq hp (factor_band hp hi) ht

lemma outer_in (hq : Prior rev N a a' q) (hi : Band N 1 q) :
    EqCarry rev b N a a' (enter rev q) := by
  apply h.toPair.sweep (Nat.div_le_self _ _) (h.band_entry (p:=1) (by decide)) hi.1 hi.2
  intro j hj hj' hr
  have hbj : Band N 1 j := ⟨hj,hj'⟩
  refine ⟨?_,h.high_outer hbj⟩
  apply sum_congr rfl
  intro k hk
  rcases factors hk hbj (.inl rfl) with hs|hs|⟨_,p,hp,he⟩
  · exact h.below hs
  · exact h.fourth hs
  · exact hq j hbj hr p k hp he

lemma changed (hq : Prior rev N a a' q) (hi : Band N 1 q)
    (hp : Factor p) (he : p*d=q) (hd : a d ≠ a' d) :
    ∃ s : Slot N, source s = d ∧ imageAt s = q := by
  have hb := factor_band hp (d:=d) (by rwa [he])
  have hm := h.low_source hq hp hb (by rw [he]; omega)
  have hs : ∃ s : Slot N, d = source s := by
    by_contra! hn
    exact hd (digits_eq (h.retained d (hb.2.trans (Nat.div_le_self _ _)) hn) hm)
  obtain ⟨s,rfl⟩ := hs
  have hu := source_unique hp (factor_allowed s) hb (source_band s)
  exact ⟨s,rfl,by rw [← factor_eq,← hu,he]⟩

lemma unique_diff (hq : Prior rev N a a' q) (hi : Band N 1 q)
    (hp : Factor p) (he : p*d=q) (hd : a d ≠ a' d) :
    proper a q + a' d = proper a' q + a d := by
  have hmem : d ∈ q.properDivisors := by
    apply Nat.mem_properDivisors.mpr
    have := hi.outer
    exact ⟨⟨p,by rw [← he,mul_comm]⟩,by rcases hp with rfl|rfl|rfl <;> omega⟩
  have hh : (∑ j ∈ q.properDivisors.erase d, a j) = ∑ j ∈ q.properDivisors.erase d, a' j := by
    apply sum_congr rfl
    intro j hj
    obtain ⟨hj,hj'⟩ := mem_erase.mp hj
    rcases factors hj' hi (.inl rfl) with hs|hs|⟨_,p',hp',he'⟩
    · exact h.below hs
    · exact h.fourth hs
    · by_contra hne
      obtain ⟨s,hs,hs'⟩ := h.changed hq hi hp he hd
      obtain ⟨t,ht,ht'⟩ := h.changed hq hi hp' he' hne
      obtain rfl := image_inj (hs'.trans ht'.symm)
      exact hj (ht.symm.trans hs)
  unfold proper
  rw [← add_sum_erase _ _ hmem,← add_sum_erase _ a' hmem,hh]
  omega

lemma recover (hi : Band N 1 q) : Recovered N a a' q := by
  induction q using WellFounded.induction (measure (rank rev N)).wf with
  | h q ih =>
    have hq : Prior rev N a a' q := fun j hj hr => ih j hr hj
    intro p d hp he
    by_contra hd
    obtain ⟨s,_,hs⟩ := h.changed hq hi hp he hd
    have hh := h.unique_diff hq hi hp he hd
    have hlow := h.low_source hq hp (factor_band hp (d:=d) (by rwa [he])) (by rw [he]; omega)
    have hc := h.outer_in hq hi
    obtain ⟨hpos,hle,_⟩ := hi.outer
    have hl := h.toPair.low hpos hle (h.outer_mod hq hi (by omega)) hc
    have h₀ := digits_eq (h.high_outer hi) hl
    have ht := target_band rev s
    obtain ⟨hr,hnext⟩ := target_rank rev s
    rw [hs] at hr hnext
    have hv := h.toPair.column_mod ht.outer.1 ht.outer.2.1
    rw [hnext] at hv
    have hm := Nat.ModEq.add_left_cancel
      ((h.inserted s).add (h.outer_mod hq ht hr.le)) hv
    have hs' := h.toPair.relation hpos hle
    unfold EqCarry at hc
    rw [split_F _ hpos,split_F _ hpos,h₀,hc] at hs'
    have he' : a d/b + boundary rev b N a' (leave rev q) =
        a' d/b + boundary rev b N a (leave rev q) := by
      apply Nat.eq_of_mul_eq_mul_left (show 0 < b by have := h.base; omega)
      rw [mul_add,mul_add]
      have h₁ := Nat.mod_add_div (a d) b
      have h₂ := Nat.mod_add_div (a' d) b
      rw [show a d % b = a' d % b from hlow] at h₁
      omega
    have hhigh : a d/b ≡ a' d/b [MOD b] :=
      Nat.ModEq.add_right_cancel hm.symm (congrArg (· % b) he')
    have hhigh' : a d/b = a' d/b := by
      change a d/b%b = a' d/b%b at hhigh
      rwa [Nat.mod_eq_of_lt (high_lt h.base h.fst d),Nat.mod_eq_of_lt (high_lt h.base h.snd d)] at hhigh
    exact hd (digits_eq hhigh' hlow)

theorem injective : Before (N+1) a a' := by
  intro i hi
  refine h.mesh (Or.inr rfl) ?_ (by omega)
  intro j hj
  by_cases he : ∃ s : Slot N, j = source s
  · obtain ⟨s,rfl⟩ := he
    exact congrArg (· / b) (h.recover (image_band s) _ _ (factor_allowed s) (factor_eq s))
  · exact h.retained _ hj (not_exists.mp he)

end Recorded

end
end OppositeCarries
