module
public import Typical.Loss

@[expose] public section

noncomputable section
namespace Typical
open Filter Topology Finset

variable {t : ℝ}

lemma small (ht : t ∈ shifts) (m : ℕ) : t * u m ∈ shifts :=
  ⟨mul_pos ht.1 (up m), (mul_le_of_le_one_right ht.1.le (u_le m)).trans_lt ht.2⟩

lemma w_scale (_ht : t ∈ shifts) (m i : ℕ) :
    w t (m+i) = w (t * u m) i * u m := by
  unfold w u
  rw [one_div,one_div,one_div,← mul_inv,add_assoc,pow_add,sub_mul,mul_assoc,inv_mul_cancel₀ (by positivity)]
  ring_nf

lemma scale_value (ht : t ∈ shifts) {A : Bits} {m : ℕ}
    (hA : ∀ i < m, A i = false) :
    value t A = value (t * u m) (fun j => A (m+j)) * u m := by
  have f := wt (s:=t) ⟨ht.1.le,ht.2⟩
  change mass (w t) A = mass _ _ * _
  rw [f.split A m,show pre (w t) A m = 0 from
    sum_eq_zero fun i hi => by simp [pick,hA i (mem_range.mp hi)],zero_add]
  unfold mass tail
  rw [← tsum_mul_right]
  apply tsum_congr
  intro i
  simp [pick,w_scale ht,ite_mul]

lemma scale_endless (A : Bits) (m : ℕ) : endless A ↔ endless (fun j => A (m+j)) := by
  constructor
  · intro h k
    obtain ⟨i,hi,e⟩ := h (m+k)
    exact ⟨i-m,by omega,by dsimp; rwa [Nat.add_sub_of_le (by omega : m ≤ i)]⟩
  · intro h k
    obtain ⟨i,hi,e⟩ := h k
    exact ⟨m+i,by omega,e⟩

lemma scale_iff (ht : t ∈ shifts) (m : ℕ) {y : ℝ} (hy : y ≤ 1) :
    (∃ A, endless A ∧ value t A = y * u m) ↔
    ∃ B, endless B ∧ value (t * u m) B = y := by
  constructor
  · rintro ⟨A,hA,e⟩
    have hzero (i : ℕ) (hi : i < m) : A i = false := by
      by_contra! hn
      have hw : u (i+1) < w t i := by
        exact one_div_lt_one_div_of_lt (one_div_pos.mp (wp ht.2 i)) (sub_lt_self _ ht.1)
      have f := wt (s:=t) ⟨ht.1.le,ht.2⟩
      have a : pick (w t) A i ≤ value t A :=
        (f.selected A).le_tsum i (fun j _ => (f.pick_range A j).1)
      rw [e,pick,ite_eq_left (by simpa using hn : A i = true)] at a
      exact (hw.trans_le (a.trans
        ((mul_le_of_le_one_left (up _).le hy).trans (anti hi)))).false
    rw [scale_value ht hzero] at e
    exact ⟨_,(scale_endless _ m).mp hA,mul_right_cancel₀ (up m).ne' e⟩
  · rintro ⟨B,hB,e⟩
    let A : Bits := fun i => if m ≤ i then B (i-m) else false
    have a : (fun j => A (m+j)) = B := by ext j; simp [A]
    refine ⟨A,(scale_endless _ m).mpr (by rwa [a]),?_⟩
    rw [scale_value ht (m:=m) (fun i hi => by simp [A,not_le.mpr hi]),a,e]

lemma total_one (ht : t ∈ shifts) : 1 ≤ tail (w t) 0 := by
  have f := wt (s:=t) ⟨ht.1.le,ht.2⟩
  have h := usum 0
  rw [u_zero] at h
  apply hasSum_le _ h (f.tailSum _)
  intro i
  simpa [add_comm] using wu (s:=t) ⟨ht.1.le,ht.2⟩ i

lemma scale_loss (ht : t ∈ shifts) (m : ℕ) {y : ℝ} (hy : y ∈ Set.Ioc (0:ℝ) 1) :
    (¬ ∃ A, endless A ∧ value t A = y * u m) ↔
    ∃ n A, last A n ∧ loss (t * u m) y n A := by
  rw [scale_iff ht m hy.2]
  exact ⟨exists_loss (small ht m) hy.1 (hy.2.trans (total_one (small ht m))),
    fun ⟨_,_,ha,hl⟩ => lost (small ht m) ha hl⟩

end Typical
