module
public import OppositeCarries.Exchange

@[expose] public section

namespace OppositeCarries
open Finset Filter
open scoped Classical Topology
noncomputable section

/-- Integers strictly above the lower cut and at most the upper cut. -/
def Band (N h i : ℕ) : Prop := 5*N/(6*h) < i ∧ i ≤ N/h

def Factor (p : ℕ) : Prop := p = 2 ∨ p = 3 ∨ p = 5

def blocks (N : ℕ) := N/180-6
abbrev Window (N : ℕ) := Fin (blocks N) × Bool
abbrev Slot (N : ℕ) := Window N × Fin 4

variable {N i j p q d : ℕ} {rev : Bool}

def start (w : Window N) := 150*(N/180)+180+30*w.1.val+(if w.2 then 2 else 25)
def imageAt (s : Slot N) := start s.1 + s.2.val
def target (rev : Bool) (s : Slot N) := if rev then imageAt s - 1 else imageAt s + 1
def beginAt (rev : Bool) (w : Window N) := if rev then start w - 1 else start w + 1
def factorAt (s : Slot N) :=
  if imageAt s % 2 = 0 then 2 else if imageAt s % 3 = 0 then 3 else 5
def source (s : Slot N) := imageAt s / factorAt s

lemma start_range (w : Window N) :
    5*N/6+1 < start w ∧ start w+4 ≤ N := by
  have h := w.1.isLt
  unfold blocks at h
  unfold start
  split <;> omega

lemma image_range (s : Slot N) : 5*N/6+1 < imageAt s ∧ imageAt s < N := by
  obtain ⟨h,h'⟩ := start_range s.1
  unfold imageAt
  omega

lemma begin_range (rev : Bool) (w : Window N) :
    N < 2*beginAt rev w ∧ beginAt rev w+3 ≤ N := by
  obtain ⟨h,h'⟩ := start_range w
  unfold beginAt
  split <;> omega

lemma target_at (rev : Bool) (w : Window N) (j : Fin 4) :
    target rev (w,j) = beginAt rev w+j.val := by
  obtain ⟨h,_⟩ := start_range w
  cases rev <;> simp [target,imageAt,beginAt] <;> omega

lemma image_inj : Function.Injective (imageAt (N:=N)) := by
  rintro ⟨⟨i,u⟩,s⟩ ⟨⟨j,v⟩,t⟩ he
  cases u <;> cases v <;> simp [imageAt,start] at he ⊢ <;>
    omega

lemma target_inj : Function.Injective (target (N:=N) rev) := by
  intro s t he
  have hs := image_range s
  have ht := image_range t
  apply image_inj
  cases rev <;> simp [target] at he <;> omega

lemma factor_allowed (s : Slot N) : Factor (factorAt s) := by
  unfold Factor factorAt
  split_ifs <;> simp

lemma factor_eq (s : Slot N) : factorAt s * source s = imageAt s := by
  rw [source,Nat.mul_div_cancel' (show factorAt s ∣ imageAt s from ?_)]
  rw [Nat.dvd_iff_mod_eq_zero]
  unfold factorAt
  split
  · assumption
  split
  · assumption
  · simp only [imageAt,start] at *
    have hj : s.2.val = 0 ∨ s.2.val = 1 ∨ s.2.val = 2 ∨ s.2.val = 3 := by omega
    rcases hj with hj|hj|hj|hj <;> cases h : s.1.2 <;>
      simp only [hj,h,Bool.false_eq_true,↓reduceIte] at * <;> omega

lemma image_band (s : Slot N) : Band N 1 (imageAt s) := by
  have := image_range s
  simp only [Band,mul_one,Nat.div_one]
  omega

lemma target_band (rev : Bool) (s : Slot N) : Band N 1 (target rev s) := by
  have := image_range s
  simp only [Band,mul_one,Nat.div_one,target]
  split <;> omega

lemma factor_band (hp : Factor p) (h : Band N 1 (p*d)) : Band N p d := by
  rcases hp with rfl|rfl|rfl <;> unfold Band at * <;> omega

lemma source_band (s : Slot N) : Band N (factorAt s) (source s) :=
  factor_band (factor_allowed s) (by rw [factor_eq]; exact image_band s)

lemma source_unique {p' : ℕ} (hp : Factor p) (hp' : Factor p')
    (h : Band N p d) (h' : Band N p' d) : p = p' := by
  rcases hp with rfl|rfl|rfl <;> rcases hp' with rfl|rfl|rfl <;>
    unfold Band at * <;> omega

lemma source_inj : Function.Injective (source (N:=N)) := by
  intro s t he
  have hp := source_unique (factor_allowed s) (factor_allowed t) (source_band s)
    (he.symm ▸ source_band t)
  apply image_inj
  rw [← factor_eq s,← factor_eq t,hp,he]

lemma source_small (s : Slot N) : N/6 < source s ∧ source s ≤ N/2 ∧ ¬ Band N 4 (source s) := by
  have h := source_band s
  rcases factor_allowed s with hp|hp|hp <;> rw [hp] at h <;> unfold Band at * <;> omega

lemma target_large (rev : Bool) (s : Slot N) : N/2 < target rev s ∧ target rev s ≤ N := by
  have := target_band rev s
  unfold Band at *
  omega

lemma source_target_ne (rev : Bool) (s t : Slot N) : source s ≠ target rev t := by
  have := source_small s
  have := target_large rev t
  omega

lemma factors {h : ℕ} (hd : d ∈ i.properDivisors) (hi : Band N h i)
    (hh : h=1 ∨ h=2 ∨ h=3 ∨ h=4 ∨ h=5) :
    d ≤ N/6 ∨ Band N 4 d ∨ h=1 ∧ ∃ p, Factor p ∧ p*d=i := by
  obtain ⟨⟨p,hp⟩,hl⟩ := Nat.mem_properDivisors.mp hd
  have he : p*d=i := by rw [hp,mul_comm]
  have hp2 : 2 ≤ p := by
    by_contra! ht
    interval_cases p <;> simp_all
  by_cases hd' : d ≤ N/6
  · exact Or.inl hd'
  have hh' : h ≤ 5 := by omega
  have hpd : h*p ≤ 5 := by
    by_contra! ht
    have h₁ := Nat.mul_le_mul_right d ht
    rw [mul_assoc,he] at h₁
    have h₂ := Nat.mul_le_of_le_div _ _ _ hi.2
    rw [mul_comm] at h₂
    change 6*d ≤ h*i at h₁
    omega
  have hpos : 1 ≤ h := by omega
  have hp' : p ≤ 5 := by nlinarith
  interval_cases p <;> rcases hh with rfl|rfl|rfl|rfl|rfl <;>
    norm_num at hpd
  all_goals
    first
    | right; right; exact ⟨rfl,_,by unfold Factor; omega,he⟩
    | right; left; unfold Band at *; omega

lemma proper_fixed (hp : Factor p ∨ p=4) (hi : Band N p i) (hd : d ∈ i.properDivisors) :
    d ≤ N/6 ∨ (p=2 ∧ Band N 4 d) := by
  have h := divisor_half hd
  have h' := factors hd hi (by unfold Factor at hp; omega)
  rcases hp with (rfl|rfl|rfl)|rfl <;> unfold Band at * <;> omega

end
end OppositeCarries
