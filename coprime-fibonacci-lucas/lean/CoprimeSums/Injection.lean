module

public import CoprimeSums.Encoding

@[expose] public section
noncomputable section
namespace CoprimeSums
open Finset

namespace World
open scoped Classical
variable {w : World} {q r R p C : ℕ} {ι F : Type} [Fintype ι] [Field F] [CharZero F]
    {color : ℕ → ι} {a : ι}

abbrev Archive (w : World) (ι : Type) [Fintype ι] (q : ℕ) {F : Type} (S : Finset F) :=
  w.Stored ι × (↥(w.rows q) → ↥S × ↥S)

def limit (w : World) (p C z : ℕ) :=
  2310*w.H+(p+1)*(w.H*z)+2*(C*(w.m+1))*w.D

set_option maxHeartbeats 800000 in
omit [Field F] [CharZero F] in
theorem archive_card (w : World) (ι : Type) [Fintype ι] (q : ℕ) (S : Finset F)
    (hp : w.m+1 ≤ 2^p) (hc : #S ≤ 2^(C*(w.m+1))) :
    Fintype.card (w.Archive ι q S) ≤ 2^(w.limit p C (Fintype.card ι)) := by
  have hn : #(w.rows q) ≤ w.D := (card_filter_le _ _).trans (by simp)
  rw [limit,pow_add]
  unfold Archive
  rw [Fintype.card_prod]
  apply Nat.mul_le_mul (w.stored_card ι p hp)
  rw [Fintype.card_fun,Fintype.card_prod,Fintype.card_coe,Fintype.card_coe]
  rw [← sq,← pow_mul]
  refine (Nat.pow_le_pow_left hc _).trans ?_
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  linarith only [Nat.mul_le_mul_left (C*(w.m+1)) hn]

theorem budget_bits (hf : w.Fit q r) (hq : q ∈ Icc 1 w.D) (hr : 0 < R)
    (f : ι → ℕ → F) (ha : f a (r%q) ≠ 0) {α : F} (hα : α ≠ 0) {T : ℕ → F}
    (hT : Recur α (digit w.S q color f) T)
    (hc : w.H*2^(w.H/2) ≤ #(w.large.filter fun n => color n = a))
    (S : Finset F) (hs : w.small q R ↑S T)
    (hp : w.m+1 ≤ 2^p) (hk : #S ≤ 2^(C*(w.m+1))) :
    w.bits q R ≤ w.limit p C (Fintype.card ι) := by
  let v (z : w.Messages q R) := Classical.choice (hf.assign hc hr (extend z) (extend_bounded z))
  have good (z : w.Messages q R) (d : ↥(w.rows q)) :=
    hs _ _ (v z).arrangement (v z).spread _ d.property
  let map (z : w.Messages q R) : w.Archive ι q S :=
    ((v z).arrangement.toDraw.store color,fun d =>
      (⟨_,(good z d).1⟩,⟨_,(good z d).2⟩))
  have hi : Function.Injective map := by
    intro z y he
    have h1 : (v z).arrangement.toDraw.store color = (v y).arrangement.toDraw.store color :=
      congrArg Prod.fst he
    have h2 := congrFun (congrArg Prod.snd he)
    have eq := read_unique (v z) (v y) hf hq f ha hα hT
      (fun d hd => congrArg (fun u : ↥S × ↥S => u.1.val) (h2 ⟨d,hd⟩))
      (fun d hd => congrArg (fun u : ↥S × ↥S => u.2.val) (h2 ⟨d,hd⟩))
      (load_store h1)
    funext d
    apply Fin.ext
    simpa only [extend,dite_eq_left d.property] using eq d.val d.property
  have he := (Fintype.card_le_of_injective map hi).trans (w.archive_card ι q S hp hk)
  rw [message_card] at he
  exact (Nat.pow_le_pow_iff_right (by decide : (1:ℕ) < 2)).mp he

end World
end CoprimeSums
