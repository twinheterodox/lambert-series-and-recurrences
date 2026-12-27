module
public import Typical.Gap

@[expose] public section

noncomputable section
namespace Typical
open Filter Topology Finset

def last (A : Bits) (n : ℕ) := A n = true ∧ ∀ i > n, A i = false

def gap (s : ℝ) (n : ℕ) := w s n - tail (w s) (n+1)

def loss (s y : ℝ) (n : ℕ) (A : Bits) :=
  value s A - gap s n < y ∧ y ≤ value s A

variable {s y : ℝ} {n : ℕ} {A : Bits}

lemma gap_anti (hs : s ∈ shifts) : Antitone (gap s) := by
  apply antitone_nat_of_succ_le
  intro i
  have h : s ∈ Set.Ico (0:ℝ) 2 := ⟨hs.1.le,hs.2⟩
  unfold gap
  rw [(wt h).tail_step (i+1)]
  linarith [half h i]

lemma lost (hs : s ∈ shifts) (hA : last A n) (h : loss s y n A) :
    ¬ ∃ B, endless B ∧ value s B = y := by
  rintro ⟨B,hB,rfl⟩
  classical
  have ex : ∃ i, A i ≠ B i := by
    obtain ⟨i,hi,e⟩ := hB (n+1)
    exact ⟨i,by simp [hA.2 i hi,e]⟩
  let i := Nat.find ex
  have e : ∀ j < i, A j = B j := fun j hj => not_not.mp (Nat.find_min ex hj)
  have ne : A i ≠ B i := Nat.find_spec ex
  have f := wt (s:=s) ⟨hs.1.le,hs.2⟩
  change mass (w s) A - gap s n < mass (w s) B ∧ mass (w s) B ≤ mass (w s) A at h
  cases hA' : A i <;> cases hB' : B i
  · exact ne (hA'.trans hB'.symm)
  · linarith [f.separation e hA' hB',strict_gap hs i]
  · have hi : i ≤ n := le_of_not_gt fun hi => by simp [hA.2 i hi] at hA'
    have z := gap_anti hs hi
    unfold gap at z h
    linarith [f.separation (fun j hj => (e j hj).symm) hB' hA']
  · exact ne (hA'.trans hB'.symm)

def acc (s y : ℝ) : ℕ → ℝ
  | 0 => 0
  | i+1 => if acc s y i + w s i < y then acc s y i + w s i else acc s y i

def greed (s y : ℝ) : Bits := fun i => decide (acc s y i + w s i < y)

lemma acc_eq (n : ℕ) : acc s y n = pre (w s) (greed s y) n := by
  induction n with
  | zero => simp [acc,pre]
  | succ n ih =>
    rw [pre_step, ← ih, acc]
    simp only [pick,greed,decide_eq_true_eq]
    split <;> simp

lemma acc_lt (hy : 0 < y) (n : ℕ) : acc s y n < y := by
  induction n with
  | zero => exact hy
  | succ n ih => rw [acc]; split <;> assumption

lemma exists_loss (hs : s ∈ shifts) (hy : 0 < y) (hy' : y ≤ tail (w s) 0)
    (hn : ¬ ∃ B, endless B ∧ value s B = y) :
    ∃ n A, last A n ∧ loss s y n A := by
  have f := wt (s:=s) ⟨hs.1.le,hs.2⟩
  by_contra! h
  have upper (i : ℕ) : y ≤ acc s y i + tail (w s) i := by
    induction i with
    | zero => simpa [acc] using hy'
    | succ i ih =>
      rw [f.tail_step i] at ih
      rw [acc]
      split
      · linarith
      · rename_i hle
        let A : Bits := fun j => if j = i then true else cut (greed s y) i j
        have ha : last A i :=
          ⟨by simp [A],fun j hj => by simp [A,cut,ne_of_gt hj,not_lt.mpr hj.le]⟩
        have ea : cut A (i+1) = A := by
          ext j
          simp only [cut]
          split
          · rfl
          · exact (ha.2 j (by omega)).symm
        have ev : value s A = acc s y i + w s i := by
          change mass (w s) A = _
          have e := f.mass_cut A (i+1)
          rw [ea,pre_step,pre_eq (B:=greed s y) (fun j hj => by simp [A,cut,hj,hj.ne])] at e
          rw [e,acc_eq]
          simp [pick,ha.1]
        apply le_of_not_gt
        intro hlo
        apply h i A ha
        unfold loss gap
        rw [ev]
        constructor <;> linarith
  have hlim : Tendsto (acc s y) atTop (𝓝 (value s (greed s y))) := by
    rw [show acc s y = pre (w s) (greed s y) by ext; apply acc_eq]
    exact (f.selected _).hasSum.tendsto_sum_nat
  have htail : Tendsto (tail (w s)) atTop (𝓝 0) := by
    unfold tail
    simpa only [add_comm] using tendsto_sum_nat_add (w s)
  have e := le_of_tendsto_of_tendsto' tendsto_const_nhds (hlim.add htail) upper
  rw [add_zero] at e
  have v := le_antisymm (le_of_tendsto' hlim fun i => (acc_lt hy i).le) e
  refine hn ⟨greed s y,?_,v⟩
  intro k
  by_contra! hk
  have a : cut (greed s y) k = greed s y := by
    ext i
    simp only [cut]
    split
    · rfl
    · have z := hk i (by omega)
      cases e : greed s y i
      · rfl
      · exact (z e).elim
  have b := f.mass_cut (greed s y) k
  rw [a,← acc_eq] at b
  have c : value s (greed s y) = acc s y k := b
  exact (acc_lt hy k).ne (c.symm.trans v)

end Typical
