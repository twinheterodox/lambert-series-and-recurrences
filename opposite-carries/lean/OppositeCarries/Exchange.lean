module
public import OppositeCarries.Columns

@[expose] public section

namespace OppositeCarries
open Finset Filter
open scoped Classical Topology
noncomputable section

variable {a u : Row} {N b t : ℕ}

def eligible (b : ℕ) (a : Row) (t : ℕ) : Prop :=
  b ≤ a t ∧ a (t+1)+2 ≤ b ∧ a (t+2)+2 ≤ b ∧ b ≤ a (t+3)

def deficit (b : ℕ) (a : Row) (n : ℕ) :=
  ∑ i ∈ range (n+1), (b^2 - a i)

lemma divisor_half {i j : ℕ} (h : j ∈ i.properDivisors) : 2*j ≤ i := by
  obtain ⟨⟨k,hk⟩,hl⟩ := Nat.mem_properDivisors.mp h
  have hh : 2 ≤ k := by
    by_contra! ht
    interval_cases k <;> simp_all
  rw [hk,mul_comm j]
  exact Nat.mul_le_mul_right _ hh

lemma swap_F (h : Before t u a) (hn : N < 2*t) {i : ℕ} (hi : i ≤ N) :
    F u i + a i = F a i + u i := by
  by_cases hl : i < t
  · rw [F_eq h hl,h i hl]
  · have hh : proper u i = proper a i := by
      apply sum_congr rfl
      intro j hj
      have := divisor_half hj
      exact h j (by omega)
    rw [split_F _ (by omega : 0 < i),split_F _ (by omega : 0 < i),hh]
    omega

lemma deficit_step (b : ℕ) (u : Row) (n : ℕ) :
    deficit b u (n+1) = deficit b u n + (b^2-u (n+1)) := sum_range_succ _ _

lemma extend_exchange (h : Before t u a) (hn : N < 2*t)
    (hu : ∀ i ≥ t+4, u i = a i) {j : ℕ} (hj : t+3 ≤ j) (hj' : j ≤ N)
    (hs : leftSum b u (t+3) = leftSum b a (t+3) ∧ rightSum b u (t+3) = rightSum b a (t+3) ∧
      deficit b u (t+3) < deficit b a (t+3)) :
    leftSum b u j = leftSum b a j ∧ rightSum b u j = rightSum b a j ∧
      deficit b u j < deficit b a j := by
  induction j,hj using Nat.le_induction with
  | base => exact hs
  | succ j hj ih =>
    obtain ⟨hl,hr,hd⟩ := ih (by omega)
    have he : F u (j+1) = F a (j+1) := by
      have := swap_F h hn hj'
      rw [hu _ (by omega)] at this
      omega
    rw [left_step,left_step,right_step,right_step,deficit_step,deficit_step,hl,hr,he,hu _ (by omega)]
    exact ⟨rfl,rfl,by omega⟩

lemma swap_sums (hb : 2 ≤ b) (ha : Valid (b^2-1) a) (hn : N < 2*t) (ht : t+3 ≤ N)
    (he : eligible b a t) (h : Before t u a) (hu : ∀ i ≥ t+4, u i = a i)
    (h₀ : u t = a t-b) (h₁ : u (t+1) = a (t+1)+(b^2+1-b))
    (h₂ : u (t+2) = a (t+2)+(b^2+1-b)) (h₃ : u (t+3) = a (t+3)-b) :
    leftSum b u N = leftSum b a N ∧ rightSum b u N = rightSum b a N ∧
      deficit b u N < deficit b a N := by
  apply extend_exchange h hn hu ht le_rfl
  cases t with
  | zero => omega
  | succ j =>
    have hbb : b+b ≤ b^2 := by nlinarith
    obtain ⟨h₄,h₅,h₆,h₇⟩ := he
    have hf₀ := swap_F h hn (show j+1 ≤ N by omega)
    have hf₁ := swap_F h hn (show j+1+1 ≤ N by omega)
    have hf₂ := swap_F h hn (show j+1+2 ≤ N by omega)
    have hf₃ := swap_F h hn ht
    have e₀ : F u (j+1)+b=F a (j+1) := by omega
    have e₁ : F u (j+1+1)+b=F a (j+1+1)+b^2+1 := by omega
    have e₂ : F u (j+1+2)+b=F a (j+1+2)+b^2+1 := by omega
    have e₃ : F u (j+1+3)+b=F a (j+1+3) := by omega
    have hl : leftSum b u j = leftSum b a j :=
      sum_congr rfl fun i hi => by rw [F_eq h (mem_range.mp hi)]
    have hr : rightSum b u j = rightSum b a j :=
      sum_congr rfl fun i hi => by rw [F_eq h (mem_range.mp hi)]
    have hd : deficit b u j = deficit b a j :=
      sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]
    refine ⟨?_,?_,?_⟩
    · simp only [left_step b _ (j+3),left_step b _ (j+2),left_step b _ (j+1),left_step b _ j,hl]
      linarith only [congrArg (fun x => b^3*x) e₀,congrArg (fun x => b^2*x) e₁,
        congrArg (fun x => b*x) e₂,e₃]
    · simp only [right_step b _ (j+3),right_step b _ (j+2),right_step b _ (j+1),
        right_step b _ j,hr]
      have h1 := congrArg (fun x => x*b^(j+1)) e₀
      have h2 := congrArg (fun x => x*b^(j+1+1)) e₁
      have h3 := congrArg (fun x => x*b^(j+1+2)) e₂
      have h4 := congrArg (fun x => x*b^(j+1+3)) e₃
      simp only [pow_succ] at h1 h2 h3 h4 ⊢
      linarith only [h1,h2,h3,h4]
    · simp only [deficit_step b _ (j+3),deficit_step b _ (j+2),deficit_step b _ (j+1),
        deficit_step b _ j,hd]
      have := ha.bound (j+1)
      have := ha.bound (j+1+3)
      rw [h₀,h₁,h₂,h₃,show j+3+1=j+1+3 by omega, show j+2+1=j+1+2 by omega]
      omega

lemma exchange (hb : 2 ≤ b) (ha : Valid (b^2-1) a) (hn : N < 2*t) (ht : t+3 ≤ N)
    (he : eligible b a t) :
    ∃ u, Valid (b^2-1) u ∧ leftSum b u N = leftSum b a N ∧
      rightSum b u N = rightSum b a N ∧ deficit b u N < deficit b a N := by
  let u := fun i => if i=t ∨ i=t+3 then a i-b
    else if i=t+1 ∨ i=t+2 then a i+(b^2+1-b) else a i
  have hh (i : ℕ) (hi : i < t ∨ t+4 ≤ i) : u i = a i := by
    simp [u,show i ≠ t by omega,show i ≠ t+1 by omega,show i ≠ t+2 by omega,show i ≠ t+3 by omega]
  refine ⟨u,⟨fun i hi => (hh i (by omega)).trans (ha.start i hi),?_⟩,
    swap_sums hb ha hn ht he (fun i hi => hh i (.inl hi)) (fun i hi => hh i (.inr hi))
      (by simp [u]) (by simp [u]) (by simp [u]) (by simp [u])⟩
  intro i
  have := ha.bound i
  have hb2 : b ≤ b^2 := by nlinarith
  obtain ⟨_,h₁,h₂,_⟩ := he
  dsimp [u]
  split
  · omega
  split
  · rename_i h
    rcases h with rfl|rfl <;> omega
  · assumption

def Clean (b N : ℕ) (u : Row) :=
  Valid (b^2-1) u ∧ ∀ t, N < 2*t → t+3 ≤ N → ¬eligible b u t

lemma clean_exists (hb : 2 ≤ b) (ha : Valid (b^2-1) a) (N : ℕ) :
    ∃ u, Clean b N u ∧ leftSum b u N = leftSum b a N ∧ Before (N+1) (read b u) (read b a) := by
  have h : ∃ k, ∃ u, Valid (b^2-1) u ∧ leftSum b u N = leftSum b a N ∧
        rightSum b u N = rightSum b a N ∧ deficit b u N = k :=
    ⟨_,a,ha,rfl,rfl,rfl⟩
  obtain ⟨u,hu,hl,hr,hd⟩ := Nat.find_spec h
  refine ⟨u,⟨hu,?_⟩,hl,?_⟩
  · intro t hn ht he
    obtain ⟨v,hv,hv',hr',hd'⟩ := exchange hb hu hn ht he
    exact Nat.find_min h (hd'.trans_eq hd) ⟨v,hv,hv'.trans hl,hr'.trans hr,rfl⟩
  · intro i hi
    rw [← right_digit (a:=u) hb (Nat.le_of_lt_succ hi),
        ← right_digit (a:=a) hb (Nat.le_of_lt_succ hi),hr]

end
end OppositeCarries
