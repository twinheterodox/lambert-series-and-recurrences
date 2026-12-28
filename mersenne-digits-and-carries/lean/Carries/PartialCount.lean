module
public import Carries.VisitMass

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory Pool
open scoped Classical

def portion (A : Set ℕ) (n : ℕ) := {d ∈ Icc 1 n | d ∈ A}

def number (A : Set ℕ) (n : ℕ) (u : Cut) : ℕ :=
  #{d ∈ portion A n | Hits d u}

def over (A : Set ℕ) (r : ℕ) := ⋃ n, {u | r < number A n u}

def Moderate (A : Set ℕ) := Summable fun i : ℕ => μ.real (over A (2^i))

variable {A : Set ℕ} {n m r s : ℕ} {u : Cut}

lemma in_portion {d} : d ∈ portion A n ↔ (1 ≤ d ∧ d ≤ n) ∧ d ∈ A := by
  simp only [portion,mem_filter,mem_Icc]

lemma size_portion (A n) : Size (portion A n) (n.factorial) :=
  fun _ h => Nat.dvd_factorial (in_portion.mp h).1.1 (in_portion.mp h).1.2

lemma portion_pos (A n) : Positive (portion A n) := fun _ h => (in_portion.mp h).1.1

lemma number_val (A n) : Val (n.factorial) (number A n) := by
  intro u v he
  apply congrArg Finset.card
  refine filter_congr fun d hd => ?_
  exact he d (size_portion A n _ hd)

lemma number_cyl (A n) : Cyl (n.factorial) (number A n) :=
  (number_val A n).cyl (Nat.factorial_pos n)

lemma number_mono (h : n ≤ m) (u : Cut) : number A n u ≤ number A m u := by
  apply card_le_card
  intro i hi
  simp only [mem_filter,in_portion] at *
  exact ⟨⟨⟨hi.1.1.1,hi.1.1.2.trans h⟩,hi.1.2⟩,hi.2⟩

lemma number_eq (A n u) : (number A n u : ℝ) = N (portion A n) u :=
  (N_select _ _).symm

lemma over_antitone (h : r ≤ s) : over A s ⊆ over A r := by
  intro u hu
  obtain ⟨n,hn⟩ := Set.mem_iUnion.mp hu
  exact Set.mem_iUnion.mpr ⟨n,lt_of_le_of_lt h hn⟩

lemma over_meas (A r) : MeasurableSet (over A r) := by
  apply MeasurableSet.iUnion
  intro i
  apply Cyl.measurableSet (d := i.factorial) _ (Nat.factorial_pos i)
  intro u v he
  simp only [Set.mem_ofPred_eq,number_cyl A i he]

lemma number_le_count (A n) (hm : 0 < m) : number A n m ≤ count A m := by
  apply card_le_card
  intro i hi
  obtain ⟨hi,h⟩ := mem_filter.mp hi
  obtain ⟨⟨hp,_⟩,ha⟩ := in_portion.mp hi
  exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(hits_nat hp m).mp h,hm.ne'⟩,ha⟩

lemma number_nat (A) (hm : 0 < m) : number A m m = count A m := by
  apply le_antisymm (number_le_count A _ hm)
  apply card_le_card
  intro i hi
  obtain ⟨hi,ha⟩ := mem_filter.mp hi
  have hd := (Nat.mem_divisors.mp hi).1
  have hp := Nat.pos_of_dvd_of_pos hd hm
  exact mem_filter.mpr ⟨in_portion.mpr ⟨⟨hp,Nat.le_of_dvd hm hd⟩,ha⟩,(hits_nat hp m).mpr hd⟩

end Carries
