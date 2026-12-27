module
public import Patterns.Fibres

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

namespace Signal
open E257 Sieve Real
open scoped Classical
variable {A : Set ℕ} {a b n t D Z k P H L K : ℕ}
open CRT Prism
variable {s l M W₀ r₀ X j y Q r : ℕ}
variable {B : Bundle K H s l M Z W₀ r₀ (s/2)} {σ : B.Idx → Bool}
variable {g : Game A a t L X B σ} {z : ℕ} {T : ℝ}
variable {m : ℕ}

/-- A bound on the number of distinct readable vectors in a single fibre. -/
def Cap (A : Set ℕ) (Z K s m : ℕ) :=
  ∀ {ι : Type} [Fintype ι] [Nonempty ι] {p : ι → Finset ℕ} {a : ℕ}, Packet a K s p →
    ∀ G : Finset (ι → ℕ), (∀ v ∈ G, Readable A Z a K p v) → G.card ≤ 2^m

theorem joint {α ι : Type} [Fintype ι] {β : ι → Type} [∀ i, DecidableEq (β i)] (f : ∀ i, α → β i)
    (G : Finset α) (he : ∀ v ∈ G, ∀ w ∈ G, (∀ i, f i v = f i w) → v = w) :
    G.card ≤ ∏ i, (G.image (f i)).card := by
  let g : α → ∀ i, β i := fun v i => f i v
  rw [← Fintype.card_piFinset]
  apply card_le_card_of_injOn g
  · exact fun v hv => Fintype.mem_piFinset.mpr fun i => mem_image_of_mem _ hv
  · exact fun v hv w hw heq => he v hv w hw (congrFun heq)

set_option maxHeartbeats 800000 in
theorem grouped (h : Cap A Z K s m) {ι : Type} [Fintype ι] {p : ι → Finset ℕ}
    (e : Packet a K s p) (f : ι → ℤ) (G : Finset (ι → ℕ))
    (hG : ∀ u ∈ G, ∀ w ∈ univ.image f, Readable A Z a K
      (fun i : {i // f i = w} => p i) (fun i => u i)) :
    G.card ≤ 2^(m * (univ.image f).card) := by
  let W := univ.image f
  let restrict (w : ↥W) (u : ι → ℕ) (i : {i // f i = w.val}) := u i
  have hi : ∀ u ∈ G, ∀ v ∈ G, (∀ w, restrict w u = restrict w v) → u = v := by
    intro u _ v _ he
    funext i
    exact congrFun (he ⟨f i,mem_image_of_mem _ (mem_univ _)⟩) ⟨i,rfl⟩
  apply (joint restrict G hi).trans
  have hc (w : ↥W) : (G.image (restrict w)).card ≤ 2^m := by
    obtain ⟨i,_,hi⟩ := mem_image.mp w.property
    have : Nonempty {i // f i = w.val} := ⟨i,hi⟩
    have h' : Packet a K s (fun i : {i // f i = w.val} => p i) := by
      obtain ⟨X,hX⟩ := e.split
      exact ⟨e.pos,e.le,fun i => e.sizes i, X,fun i => hX i⟩
    apply h h'
    intro v hv
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hv
    exact hG u hu _ w.property
  apply (Finset.prod_le_prod (fun w _ => hc w)).trans
  rw [prod_const,card_univ,Fintype.card_coe,← pow_mul]

theorem incompatible (h : Cap A Z K s m) (hl : K*4^s*m < (2^l)^s)
    (f : Fin K → (B.Idx → Bool) → B.Idx → ℕ)
    (e : ∀ σ σ', (∀ j, f j σ = f j σ') → σ = σ')
    (hc : ∀ j : Fin K, ∃ a, Packet a K s B.path ∧ ∀ σ w, w ∈ univ.image (fun i => B.h i (j.val+1)) →
      Readable A Z a K (fun i : {i // B.h i (j.val+1) = w} => B.path i) (fun i => f j σ i)) :
    False := by
  let n (j : Fin K) := (univ.image fun i => B.h i (j.val+1)).card
  have h1 := joint f univ (fun u _ v _ => e u v)
  have h2 (j : Fin K) : (univ.image (f j)).card ≤ 2^(m*n j) := by
    obtain ⟨a,ha,hw⟩ := hc j
    apply grouped h ha (fun i => B.h i (j.val+1))
    intro v hv
    obtain ⟨σ,_,rfl⟩ := mem_image.mp hv
    exact hw σ
  have h3 := h1.trans (Finset.prod_le_prod (fun j _ => h2 j))
  rw [card_univ,Fintype.card_fun,Fintype.card_bool,prod_pow_eq_pow_sum] at h3
  have hn := (pow_le_pow_iff_right₀ (by decide : (1:ℕ)<2)).mp h3
  have h4 (j : Fin K) : (2^l)^s*(m*n j) ≤ m*(4^s*Fintype.card B.Idx) := by
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ (B.few _ (by omega) j.isLt)
  have h5 := sum_le_sum (s:=univ) fun j _ => h4 j
  rw [← mul_sum,sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at h5
  have h6 := (Nat.mul_le_mul_left _ hn).trans h5
  apply (Nat.mul_lt_mul_of_pos_right hl B.pos).not_ge
  exact h6.trans_eq (by ac_rfl)

end Signal

end Patterns
