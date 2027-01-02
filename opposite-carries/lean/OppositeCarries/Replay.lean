module
public import OppositeCarries.Windows

@[expose] public section

namespace OppositeCarries
open Finset Filter
open scoped Classical Topology
noncomputable section

variable {rev : Bool} {b N i j l u : ℕ} {a a' : Row}

def rank (rev : Bool) (N i : ℕ) := if rev then N-i else i

def EqCarry (rev : Bool) (b N : ℕ) (a a' : Row) (i : ℕ) :=
  boundary rev b N a i = boundary rev b N a' i

structure Pair (rev : Bool) (b N : ℕ) (a a' : Row) : Prop where
  base : 2 ≤ b
  fst : Valid (b^2-1) a
  snd : Valid (b^2-1) a'
  fixed : ∀ i, 0 < i → i ≤ N → out rev b N a i = out rev b N a' i

lemma digits_eq {v w : ℕ} (hh : v/b = w/b) (hl : v ≡ w [MOD b]) : v=w := by
  conv => lhs; rw [← Nat.mod_add_div v b,hh,show v%b=w%b from hl]
  exact Nat.mod_add_div _ _

lemma high_lt (hb : 2 ≤ b) (ha : Valid (b^2-1) a) (i : ℕ) : a i / b < b := by
  rw [Nat.div_lt_iff_lt_mul (by omega : 0 < b)]
  have := ha.bound i
  rw [← sq]
  have : 0 < b^2 := by positivity
  omega

namespace Pair
variable (h : Pair rev b N a a')
include h

lemma relation (hi : 0 < i) (hi' : i ≤ N) :
    F a i + boundary rev b N a (enter rev i) +
      b * boundary rev b N a' (leave rev i) =
    F a' i + boundary rev b N a' (enter rev i) +
      b * boundary rev b N a (leave rev i) := by
  rw [column h.base hi hi',column h.base hi hi',h.fixed i hi hi']
  omega

lemma column_mod (hi : 0 < i) (hi' : i ≤ N) :
    (a i + proper a i + boundary rev b N a (enter rev i)) ≡
    (a' i + proper a' i + boundary rev b N a' (enter rev i)) [MOD b] := by
  rw [← split_F _ hi,← split_F _ hi,column h.base hi hi',column h.base hi hi',
    h.fixed i hi hi']
  exact (Nat.add_mul_mod_self_left _ _ _).trans (Nat.add_mul_mod_self_left _ _ _).symm

lemma low (hi : 0 < i) (hi' : i ≤ N) (hp : proper a i ≡ proper a' i [MOD b])
    (hc : EqCarry rev b N a a' (enter rev i)) : a i ≡ a' i [MOD b] :=
  Nat.ModEq.add_right_cancel hp (Nat.ModEq.add_right_cancel
    (congrArg (· % b) hc) (h.column_mod hi hi'))

lemma step (hi : 0 < i) (hi' : i ≤ N) (hp : proper a i = proper a' i)
    (hh : a i/b = a' i/b) (hc : EqCarry rev b N a a' (enter rev i)) :
    a i = a' i ∧ EqCarry rev b N a a' (leave rev i) := by
  have he := digits_eq hh (h.low hi hi' (congrArg (· % b) hp) hc)
  refine ⟨he,?_⟩
  have hs := h.relation hi hi'
  unfold EqCarry at *
  rw [split_F _ hi,split_F _ hi,hp,he,hc] at hs
  exact Nat.eq_of_mul_eq_mul_left (show 0 < b by have := h.base; omega)
    (Nat.add_left_cancel hs).symm

/-- Replay one segment from its entering boundary up to, but excluding, i. -/
lemma sweep (hu : u ≤ N) (hs : EqCarry rev b N a a' (if rev then u+1 else l+1))
    (hi : l < i) (hi' : i ≤ u)
    (prev : ∀ j, l < j → j ≤ u → rank rev N j < rank rev N i →
      proper a j = proper a' j ∧ a j / b = a' j / b) :
    EqCarry rev b N a a' (enter rev i) := by
  induction i using WellFounded.induction (measure (rank rev N)).wf with
  | h i ih =>
    by_cases ht : enter rev i = (if rev then u+1 else l+1)
    · rw [ht]
      exact hs
    let j := if rev then i+1 else i-1
    have hj : l < j ∧ j ≤ u ∧ rank rev N j < rank rev N i ∧ leave rev j = enter rev i := by
      cases rev <;> simp [rank,enter,leave,j] at * <;> omega
    obtain ⟨hj,hj',hr,he⟩ := hj
    have hc := ih j hr hj hj' fun k hk hk' hkr => prev k hk hk' (hkr.trans hr)
    obtain ⟨hp,hh⟩ := prev j hj hj' hr
    rw [← he]
    exact (h.step (by omega) (by omega) hp hh hc).2

lemma replay (hu : u ≤ N) (hs : EqCarry rev b N a a' (if rev then u+1 else l+1))
    (data : ∀ j, l < j → j ≤ u → proper a j = proper a' j ∧ a j / b = a' j / b)
    (hi : l < i) (hi' : i ≤ u) : a i = a' i := by
  have h₀ := h.sweep hu hs hi hi' (fun j hj hj' _ => data j hj hj')
  exact (h.step (by omega) (by omega) (data i hi hi').1 (data i hi hi').2 h₀).1

end Pair

def stride (N r : ℕ) := N/r+1

/-- Boundaries on a regular mesh, at its last cut and at the ends of the five bands. -/
def Cuts (N r i : ℕ) : Prop :=
  i = N+1 ∨ i = N/6+1 ∨ (∃ j ≤ r, i = j*stride N r+1) ∨
    ∃ p ≤ 5, i = 5*N/(6*p)+1 ∨ i = N/p+1

variable {r : ℕ}

structure Recorded (rev : Bool) (b N r : ℕ) (a a' : Row)  : Prop extends Pair rev b N a a' where
  positive : 0 < r
  cuts : ∀ i, i ≤ N+1 → Cuts N r i → EqCarry rev b N a a' i
  early : Before (stride N r) a a'
  retained : ∀ i ≤ N, (∀ s : Slot N, i ≠ source s) → a i/b = a' i/b
  inserted : ∀ s : Slot N, a (target rev s) ≡ a' (target rev s) [MOD b]

namespace Recorded
variable (h : Recorded rev b N r a a')
include h

lemma mesh {v : ℕ} (hv : v = N/6 ∨ v = N)
    (hh : ∀ i ≤ v, a i/b = a' i/b) (hi : i ≤ v) : a i = a' i := by
  have hv' : v ≤ N := by omega
  have hw : 0 < stride N r := Nat.succ_pos _
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases he : i < stride N r
    · exact h.early i he
    let j := (i-1)/stride N r
    let l := j*stride N r
    let u := min v ((j+1)*stride N r)
    have hj : j < r := by
      have ht := (Nat.div_lt_iff_lt_mul h.positive).mp
        (show N/r < stride N r from Nat.lt_succ_self _)
      rw [mul_comm] at ht
      exact (Nat.div_lt_iff_lt_mul hw).mpr (by omega)
    have hl : l < i := by
      have hi' := Nat.div_mul_le_self (i-1) (stride N r)
      unfold l j
      omega
    have hu : i ≤ u := by
      have ht := (Nat.div_lt_iff_lt_mul hw).mp (Nat.lt_succ_self j)
      change i-1 < (j+1)*stride N r at ht
      unfold u
      omega
    have hu' : u ≤ v := min_le_left _ _
    have hc : EqCarry rev b N a a' (if rev then u+1 else l+1) := by
      apply h.cuts
      · split <;> omega
      split
      · by_cases ht : v ≤ (j+1)*stride N r
        · have : u = v := min_eq_left ht
          rcases hv with hv|hv
          · exact .inr (.inl (by omega))
          · exact .inl (by omega)
        · exact .inr (.inr (.inl ⟨j+1,hj,congrArg Nat.succ (min_eq_right (by omega))⟩))
      · exact .inr (.inr (.inl ⟨j,hj.le,rfl⟩))
    refine h.toPair.replay (hu'.trans hv') hc ?_ hl hu
    intro k _ hk
    refine ⟨?_,hh k (by omega)⟩
    apply sum_congr rfl
    intro d hd
    have hd' := divisor_half hd
    have hku : k ≤ l + stride N r := by
      have : k ≤ (j+1)*stride N r := hk.trans (min_le_right _ _)
      rwa [add_mul,one_mul] at this
    exact ih d (by omega) (by omega)

lemma below (hi : i ≤ N/6) : a i = a' i :=
  h.mesh (.inl rfl) (fun j hj => h.retained j (by omega)
    (fun s => by have := source_small s; omega)) hi

lemma band_entry {p : ℕ} (hp : p ≤ 5) :
    EqCarry rev b N a a' (if rev then N/p+1 else 5*N/(6*p)+1) := by
  apply h.cuts
  · rcases Nat.eq_zero_or_pos p with rfl|hpos
    · simp
    · have ht : 5*N/(6*p) ≤ N := by
        apply Nat.div_le_of_le_mul
        nlinarith
      have := Nat.div_le_self N p
      split <;> omega
  exact .inr (.inr (.inr ⟨p,hp,by split <;> simp⟩))

lemma fourth (hi : Band N 4 i) : a i = a' i := by
  refine h.toPair.replay (Nat.div_le_self _ _) (h.band_entry (p:=4) (by decide)) ?_ hi.1 hi.2
  intro j hj hj'
  have hf : Band N 4 j := ⟨hj,hj'⟩
  refine ⟨?_,h.retained j (by omega) ?_⟩
  · apply sum_congr rfl
    intro d hd
    exact h.below ((proper_fixed (Or.inr rfl) hf hd).resolve_right (by simp))
  · rintro s rfl
    exact (source_small s).2.2 hf

lemma source_proper {p : ℕ} (hp : Factor p) (hi : Band N p i) :
    proper a i = proper a' i := by
  apply sum_congr rfl
  intro d hd
  rcases proper_fixed (Or.inl hp) hi hd with hh|hh
  · exact h.below hh
  · exact h.fourth hh.2

end Recorded

end
end OppositeCarries
