module

public import PrimeWords.Denominators

@[expose] public section
noncomputable section
namespace PrimeWords
open Finset


variable {α ι : Type} [Fintype ι] [DecidableEq ι] {D a N K d : ℕ} {T R : ι → Finset ℕ}
    {u : ι → ℕ} {χ : ℕ → Option α}

def peers (π : ℕ → ι → ℕ) (k : ℕ) (i : ι) :=
  (univ.filter fun j => π k j = π k i).erase i

theorem peers_iff {π : ℕ → ι → ℕ} {k : ℕ} {i j : ι} :
    j ∈ peers π k i ↔ j ≠ i ∧ π k j = π k i := by simp [peers]

theorem peers_eq {π : ℕ → ι → ℕ} {k : ℕ} {i j : ι} (e : π k i = π k j) :
    #(peers π k i) = #(peers π k j) := by
  unfold peers
  rw [card_erase_of_mem (by simp),card_erase_of_mem (by simp),e]

def displayed (π : ℕ → ι → ℕ) (q : ι → ℕ) (f : ι → ℕ → ℕ) (k : ℕ) (i : ι) :=
  portion (fun j => (q j).primeFactors) i (peers π k i) (f i) k

variable [DecidableEq α]

def Synchronized (χ : ℕ → Option α) (d K : ℕ) (π : ℕ → ι → ℕ) (q : ι → ℕ)
    (f : ι → ℕ → ℕ) :=
  (∀ i p, f i p ≤ K) ∧ ∀ k, 0 < k → k ≤ K → ∀ i j, π k i = π k j →
    Match d (word χ (displayed π q f k i)) (word χ (displayed π q f k j))

def Mask (ι : Type) [Fintype ι] (d K : ℕ) (l : List (ℕ × α)) :=
  ∀ k ≤ K, ∀ n ≤ Fintype.card ι, ∀ w : ι → List α,
    (∀ i, (w i).length ≤ Fintype.card ι * (20000 * Fintype.card ι)) →
    ∃ z, ∀ i, ∃ v, Tagged n k l v ∧ Match d (v++w i) z

theorem aligned {l : List (ℕ × α)} (π : ℕ → ι → ℕ)
    (h : Packed D a N u T R) (m : Mask ι d K l) (t : Available χ T l) :
    ∃ f, Synchronized χ d K π (den D a u) f := by
  classical
  let G := peers π
  let tail := fun k i => word χ ((G k i).biUnion R)
  have ht (k : ℕ) (i : ι) :
      (tail k i).length ≤ Fintype.card ι * (20000 * Fintype.card ι) :=
    (word_length _ _).trans ((card_biUnion_le_card_mul _ _ _ (fun j _ => h.cap j)).trans
      (Nat.mul_le_mul_right _ (card_le_univ _)))
  choose! z hz using fun k hk n hn => m k hk n hn (tail k) (ht k)
  choose! v hv hm using fun k hk i => hz k hk #(G k i) (card_le_univ _) i
  choose! F bound he using fun i => t i (fun k => G k i) K (fun k => v k i)
    (fun _ => notMem_erase _ _) (fun k _ hk => hv k hk i)
  let f := fun i p => if p ∈ T i then F i p else 0
  refine ⟨f,fun i p => by unfold f;split;exact bound _ _;exact Nat.zero_le _,?_⟩
  intro k hk hu
  have common (i : ι) : Match d (word χ (displayed π (den D a u) f k i))
      (z k #(G k i)) := by
    have eq : displayed π (den D a u) f k i =
        portion T i (G k i) (F i) k ∪ (G k i).biUnion R := by
      have hx : ((T i ∪ R i).filter fun p => f i p = k) =
          (T i).filter fun p => F i p = k := by
        ext p
        by_cases hp : p ∈ T i <;> simp [f,hp,hk.ne]
      unfold displayed portion
      simp_rw [h.primes]
      rw [biUnion_union,hx]
      unfold G; ac_rfl
    have sep : Before (portion T i (G k i) (F i) k) ((G k i).biUnion R) := by
      intro p hp q hq
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp hq
      refine lt_of_le_of_lt ?_ (h.high j q hj)
      rcases mem_union.mp hp with h₁|h₁
      · obtain ⟨m,_,hh⟩ := mem_biUnion.mp h₁
        exact (h.low m p hh).2
      exact (h.low i p (mem_filter.mp h₁).1).2
    rw [eq,word_join _ sep,he i k hk hu]
    exact hm k hu i
  intro i j e
  have h₁ := common i
  have hh : #(G k i) = #(G k j) := peers_eq e
  rw [hh] at h₁
  exact h₁.trans (common j).symm

end PrimeWords
