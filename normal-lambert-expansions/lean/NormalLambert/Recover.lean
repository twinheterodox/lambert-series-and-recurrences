module
public import NormalLambert.Sparse

@[expose] public section
namespace NormalLambert
open LargeBases Filter
noncomputable section
open scoped Classical
variable {b M d H : ℕ} {h : ℝ → ℝ} {f g : ℕ → ℕ}

/-- Pointwise cancellation of a common subrecord. -/
lemma cancel (hf : Bound f b M) (hg : Bound g b M) (he : value f b = value g b) :
    value (fun i => f i - g i) b = value (fun i => g i - f i) b := by
  have h1 := converges hf.base (M:=M)
    (fun i => (Nat.sub_le (f i) (g i)).trans (hf.bound i))
  have h2 := converges hg.base (M:=M)
    (fun i => (Nat.sub_le (g i) (f i)).trans (hg.bound i))
  unfold value at *
  rw [← sub_eq_zero, ← h1.tsum_sub h2]
  rw [← sub_eq_zero, ← (converges hf.base hf.bound).tsum_sub (converges hg.base hg.bound)] at he
  refine Eq.trans (tsum_congr ?_) he
  intro i
  rw [← sub_div,← sub_div]
  congr 1
  rcases le_total (f i) (g i) with hi|hi
  · rw [Nat.sub_eq_zero_of_le hi,Nat.cast_zero,Nat.cast_sub hi]
    ring
  · rw [Nat.sub_eq_zero_of_le hi,Nat.cast_zero,Nat.cast_sub hi]
    ring

def Controls (U : Set ℕ) (b M R : ℕ) : Prop :=
  ∀ f g : ℕ → ℕ, Bound f b M → Bound g b M → value f b = value g b →
    (∀ n ∈ U, f n = g n) → (∀ n ≤ R, f n = g n) → f = g

def Rule (b M H d : ℕ) (L : Finset ℕ) : Prop :=
  0 < d → ¬ d ∣ cap H →
  ∀ f g : ℕ → ℕ, Bound f b M → Bound g b M → value f b = value g b →
    (∀ n ∈ L, f n = 0) → (∀ n ∈ L, g n = 0) →
    (∀ n, 0 < n → n < d → ¬ n ∣ cap H → f n = g n) → f d = g d

lemma rules {J : ℕ} (hw : Fits b M J H) (d : ℕ) :
    ∃ B : ℕ, ∀ N : ℕ, ∃ L : Finset ℕ, L.card ≤ B ∧ (∀ n ∈ L, N < n) ∧ Rule b M H d L := by
  by_cases h : 0 < d ∧ ¬ d ∣ cap H
  · obtain ⟨B,hB⟩ := remote hw h.1 h.2
    refine ⟨B,fun N => ?_⟩
    obtain ⟨L,hl,hn,hL⟩ := hB N
    exact ⟨L,hl,hn,fun _ _ => hL⟩
  exact ⟨0,fun _ => ⟨∅,le_rfl,by simp,fun hd hne => (h ⟨hd,hne⟩).elim⟩⟩

lemma control {U : Set ℕ} (hr : ∀ d, ∃ L : Finset ℕ, ↑L ⊆ U ∧ Rule b M H d L) :
    Controls U b M (cap H) := by
  intro f g hf hg he hu hp
  let a (i : ℕ) := f i - g i
  let c (i : ℕ) := g i - f i
  have ha : Bound a b M := ⟨hf.base,fun i => (Nat.sub_le _ _).trans (hf.bound i)⟩
  have hc : Bound c b M := ⟨hg.base,fun i => (Nat.sub_le _ _).trans (hg.bound i)⟩
  suffices ∀ d, a d = c d by
    funext d
    have hd := this d
    unfold a c at hd
    omega
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    by_cases h : d ≤ cap H
    · simp [a,c,hp d h]
    have hd : 0 < d := by omega
    have hne : ¬ d ∣ cap H := fun t => h (Nat.le_of_dvd (Nat.factorial_pos _) t)
    obtain ⟨L,hl,hL⟩ := hr d
    exact hL hd hne a c ha hc (cancel hf hg he)
      (fun n hn => by simp [a,hu n (hl hn)]) (fun n hn => by simp [c,hu n (hl hn)])
      (fun n _ hlt _ => ih n hlt)

/-- A single set works for all bases, bounds and totals. Only the
length of the initial segment depends on the base and the bound. -/
theorem universal (hh : Tendsto h atTop atTop) :
    ∃ U, Sparse h U ∧ 2 ∈ U ∧ (∀ b M, 2 ≤ b → ∃ R, Controls U b M R) ∧
      ∀ a a', Digits 4 a → Digits 4 a' → value a 2 = value a' 2 →
        (∀ n ∈ U, a n = a' n) → a = a' := by
  choose J H hw using (fun b M : ℕ => choose_window (show 2 ≤ b+2 by omega) M)
  let P (i : ℕ × ℕ × ℕ) := Rule (i.1+2) i.2.1 (H i.1 i.2.1) i.2.2
  obtain ⟨U,hu,hi,hr⟩ := sparsify hh (max 2 (cap (H 0 3))) P
    (fun i => rules (hw i.1 i.2.1) i.2.2)
  have hctl (b M : ℕ) : Controls U (b+2) M (cap (H b M)) :=
    control (fun d => hr (b,M,d))
  refine ⟨U,hu,hi _ (by decide) (le_max_left _ _),?_,?_⟩
  · intro b M hb
    obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le' hb
    exact ⟨_,hctl c M⟩
  intro a a' ha ha' he hz
  apply hctl 0 3 a a' ⟨by decide,fun i => by have := ha.2 i; omega⟩
    ⟨by decide,fun i => by have := ha'.2 i; omega⟩ he hz
  intro n hn
  by_cases hn' : n = 0
  · rw [hn',ha.1,ha'.1]
  exact hz n (hi n (Nat.pos_of_ne_zero hn') (hn.trans (le_max_right _ _)))

end
end NormalLambert
