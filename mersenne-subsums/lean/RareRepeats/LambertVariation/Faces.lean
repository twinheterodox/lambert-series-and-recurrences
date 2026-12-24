module

public import RareRepeats.LambertVariation.Spectrum

@[expose] public section
noncomputable section
namespace LambertVariation.Cube
open Finset Real Filter
open scoped Classical

def side (E : Finset ℕ) (r : ℕ → ℕ) : ℕ := ∏ p ∈ E, p^(r p)
def corners (f : ℕ → ℤ) (E : Finset ℕ) (r : ℕ → ℕ) (n : ℕ) : ℤ :=
  ∑ T ∈ E.powerset, f (n*side T r)
def primes (E : Finset ℕ) := ∀ p ∈ E, Nat.Prime p

variable {E S : Finset ℕ} {r u : ℕ → ℕ} {p n : ℕ} {f : ℕ → ℤ}

theorem primes.subset (h : primes E) (hs : S ⊆ E) : primes S := fun p hp => h p (hs hp)
theorem primes.pos (h : primes E) (r : ℕ → ℕ) : 0 < side E r :=
  prod_pos fun p hp => pow_pos (h p hp).pos _

theorem side_add (hp : p ∉ E) (r : ℕ → ℕ) :
    side (insert p E) r = p^(r p)*side E r := prod_insert hp

theorem split (hp : p ∉ E) (f : ℕ → ℤ) (r : ℕ → ℕ) (n : ℕ) :
    corners f (insert p E) r n = corners f E r n + corners f E r (n*p^(r p)) := by
  unfold corners
  rw [sum_powerset_insert hp]
  refine congrArg (_ + ·) (sum_congr rfl ?_)
  intro T hT
  rw [side_add (notMem_mono (mem_powerset.mp hT) hp),mul_assoc]

theorem fold (hp : p ∉ E) (f : ℕ → ℤ) (r : ℕ → ℕ) (n : ℕ) :
    corners f (insert p E) r n = corners (fun x => f x + f (x*p^(r p))) E r n := by
  rw [split hp]
  unfold corners
  rw [sum_add_distrib]
  refine congrArg (_ + ·) (sum_congr rfl ?_)
  intro T _
  rw [mul_right_comm]

theorem step {g : ℕ → ℤ} {q m : ℕ} (h : ¬(2:ℤ) ∣ g n + g (n*q^m)) :
    ∃ k < m, ¬(2:ℤ) ∣ g (n*q^k) + g (n*q^k*q) := by
  induction m with
  | zero => simp at h;omega
  | succ m ih =>
    rw [pow_succ,← mul_assoc] at h
    by_cases u : (2:ℤ) ∣ g n + g (n*q^m)
    · exact ⟨m,by omega,by omega⟩
    obtain ⟨k,hk,hg⟩ := ih u
    exact ⟨k,by omega,hg⟩

/-- Pass to any subfamily and lengths dividing the original lengths. -/
theorem shorten (he : primes E) (hs : S ⊆ E)
    (h : ∀ p ∈ S, u p ∣ r p) (ho : ¬(2:ℤ) ∣ corners f E r n) :
    ∃ l : ℕ, 0 < l ∧ l * side S u ≤ side E r ∧ ¬(2:ℤ) ∣ corners f S u (n*l) := by
  induction E using Finset.induction_on generalizing S f n with
  | empty =>
    have : S = ∅ := by simpa using hs
    subst S
    exact ⟨1,by decide,by simp [side],by simpa [corners,side] using ho⟩
  | @insert p E hp ih =>
    have hx := he.subset (subset_insert p E)
    have hq := (he p (mem_insert_self _ _)).pos
    rw [side_add hp]
    by_cases ha : p ∈ S
    · let T := S.erase p
      have ht : T ⊆ E := by
        intro x hxt
        exact (mem_insert.mp (hs (mem_erase.mp hxt).2)).resolve_left (mem_erase.mp hxt).1
      have hh := fun x hxt => h x ((mem_erase.mp (show x ∈ T from hxt)).2)
      rw [fold hp] at ho
      obtain ⟨l,hl,hw,ho'⟩ := ih hx ht hh ho
      have he' : corners (fun x => f x + f (x*p^(r p))) T u (n*l) =
          corners f T u (n*l) + corners f T u (n*l*p^(r p)) := by
        unfold corners
        rw [sum_add_distrib]
        refine congrArg (_ + ·) (sum_congr rfl ?_)
        intro W _
        rw [mul_right_comm]
      rw [he'] at ho'
      obtain ⟨m,hm⟩ := h p ha
      rw [hm,pow_mul] at ho'
      obtain ⟨k,hk,hg⟩ := step (g:=corners f T u) ho'
      have heq : S = insert p T := (insert_erase ha).symm
      rw [heq,side_add (show p ∉ T by simp [T])]
      refine ⟨l*(p^u p)^k,by positivity,?_,?_⟩
      · rw [hm,pow_mul]
        have hv := Nat.pow_le_pow_right (pow_pos hq (u p)) (show k+1 ≤ m from hk)
        rw [pow_succ] at hv
        convert Nat.mul_le_mul hv hw using 1
        ring
      · rw [split (show p ∉ T by simp [T]),← mul_assoc]
        exact hg
    · have ht : S ⊆ E := by
        intro x hxt
        exact (mem_insert.mp (hs hxt)).resolve_left (fun eq => ha (eq ▸ hxt))
      rw [split hp] at ho
      by_cases he' : (2:ℤ) ∣ corners f E r n
      · obtain ⟨l,hl,hw,hg⟩ := ih hx ht h
          (show ¬(2:ℤ) ∣ corners f E r (n*p^r p) by omega)
        exact ⟨p^r p*l,by positivity,by rw [mul_assoc];gcongr,by rwa [← mul_assoc]⟩
      obtain ⟨l,hl,hw,hg⟩ := ih hx ht h he'
      exact ⟨l,hl,hw.trans (Nat.le_mul_of_pos_left _ (by positivity)),hg⟩

end LambertVariation.Cube
