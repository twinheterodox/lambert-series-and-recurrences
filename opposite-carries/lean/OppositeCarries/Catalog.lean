module
public import OppositeCarries.Recovery
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sum

@[expose] public section

namespace OppositeCarries
open Finset Filter
open scoped Classical Topology
noncomputable section

variable {b N r : ℕ} {rev : Bool}

abbrev Quad (b : ℕ) := Fin (b^2) × Fin (b^2) × Fin (b^2) × Fin (b^2)
def bad (u : Quad b) :=
  b ≤ u.1.val ∧ u.2.1.val+2 ≤ b ∧ u.2.2.1.val+2 ≤ b ∧ b ≤ u.2.2.2.val

abbrev Good (b : ℕ) := {u : Quad b // ¬bad u}
abbrev Forbidden (b : ℕ) := Fin (b^2-b) × Fin (b-1) × Fin (b-1) × Fin (b^2-b)
def loss (b : ℕ) := (b^2-b)^2*(b-1)^2

lemma bad_count (hb : 2 ≤ b) : loss b ≤ Fintype.card {u : Quad b // bad u} := by
  have hh : b ≤ b^2 := by nlinarith
  let f : Forbidden b → {u : Quad b // bad u} := fun u =>
    ⟨(⟨u.1.val+b,by omega⟩,⟨u.2.1.val,by omega⟩,⟨u.2.2.1.val,by omega⟩,
        ⟨u.2.2.2.val+b,by omega⟩),by simp [bad]; omega⟩
  have hf : Function.Injective f := by
    rintro ⟨i,j,k,l⟩ ⟨i',j',k',l'⟩ hh'
    simp [f] at hh'
    simp [Fin.ext_iff,hh']
  have hs : Fintype.card (Forbidden b) = loss b := by
    simp only [Forbidden,Fintype.card_prod,Fintype.card_fin,loss]
    ring
  exact hs ▸ Fintype.card_le_of_injective f hf

lemma quad_count (b : ℕ) : Fintype.card (Quad b) = b^8 := by
  simp only [Quad,Fintype.card_prod,Fintype.card_fin]
  ring

lemma loss_le (hb : 2 ≤ b) : loss b ≤ b^8 := by
  rw [← quad_count]
  exact (bad_count hb).trans (Fintype.card_le_of_injective Subtype.val Subtype.val_injective)

lemma good_count (hb : 2 ≤ b) : Fintype.card (Good b) ≤ b^8-loss b := by
  unfold Good
  rw [Fintype.card_subtype_compl,quad_count]
  exact Nat.sub_le_sub_left (bad_count hb) _

def omitted (rev : Bool) (N : ℕ) : Finset ℕ :=
  univ.image (source (N:=N)) ∪ univ.image (target (N:=N) rev)

def rest (rev : Bool) (N : ℕ) := range (N+1) \ omitted rev N

lemma rest_count (rev : Bool) (N : ℕ) :
    #(rest rev N) + 8*(blocks N*2) = N+1 := by
  have hd : Disjoint (univ.image (source (N:=N))) (univ.image (target (N:=N) rev)) := by
    rw [disjoint_left]
    intro i hi hi'
    obtain ⟨s,_,rfl⟩ := mem_image.mp hi
    obtain ⟨t,_,ht⟩ := mem_image.mp hi'
    exact source_target_ne rev s t ht.symm
  have hc : #(omitted rev N) = 8*(blocks N*2) := by
    rw [omitted,card_union_of_disjoint hd,card_image_of_injective _ source_inj,
      card_image_of_injective _ target_inj]
    simp only [card_univ,Slot,Window,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool]
    ring
  have hs : omitted rev N ⊆ range (N+1) := by
    intro i hi
    rw [mem_range]
    rcases mem_union.mp hi with h|h
    · obtain ⟨s,_,rfl⟩ := mem_image.mp h
      have := source_small s
      omega
    · obtain ⟨s,_,rfl⟩ := mem_image.mp h
      exact Nat.lt_succ_of_le (target_large rev s).2
  rw [rest,card_sdiff_of_subset hs,← hc,Nat.sub_add_cancel (card_le_card hs),card_range]

abbrev Label (r : ℕ) := Fin (r+1) ⊕ Bool ⊕ (Fin 6 × Bool)

def position (N r : ℕ) : Label r → ℕ
  | .inl j => j.val*stride N r+1
  | .inr (.inl m) => if m then N+1 else N/6+1
  | .inr (.inr (p,m)) => if m then N/p.val+1 else 5*N/(6*p.val)+1

lemma locate {i : ℕ} (hi : Cuts N r i) : ∃ j : Label r, position N r j = i := by
  rcases hi with rfl|rfl|⟨j,hj,rfl⟩|⟨p,hp,hp'|hp'⟩
  · exact ⟨.inr (.inl true),rfl⟩
  · exact ⟨.inr (.inl false),rfl⟩
  · exact ⟨.inl ⟨j,by omega⟩,rfl⟩
  · exact ⟨.inr (.inr (⟨p,by omega⟩,false)),hp'.symm⟩
  · exact ⟨.inr (.inr (⟨p,by omega⟩,true)),hp'.symm⟩

def capacity (b N : ℕ) := (N+1)*b^2+1

abbrev Code (rev : Bool) (b N r : ℕ) :=
  (Label r → Fin (capacity b N)) × (Fin (stride N r) → Fin (b^2)) ×
  (↥(rest rev N) → Fin b) × (Window N → Good b)

def countBound (rev : Bool) (b N r : ℕ) :=
  (capacity b N)^(r+15) * ((b^2)^stride N r * (b^(rest rev N).card * (b^8-loss b)^(blocks N*2)))

theorem code_count (hb : 2 ≤ b) (rev : Bool) (N r : ℕ) :
    Fintype.card (Code rev b N r) ≤ countBound rev b N r := by
  have hl : Fintype.card (Label r) = r+15 := by
    simp only [Label,Fintype.card_sum,Fintype.card_fin,Fintype.card_prod,Fintype.card_bool]
  simp only [Code,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,hl,Fintype.card_coe,
    Window,Fintype.card_bool,countBound]
  gcongr
  exact good_count hb

end
end OppositeCarries
