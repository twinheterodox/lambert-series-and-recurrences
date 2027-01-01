module
public import NormalLambert.Packing
public import Mathlib.Topology.MetricSpace.HausdorffDimension

@[expose] public section
namespace NormalLambert
open LargeBases Finset Filter MeasureTheory
open scoped Classical Topology ENNReal
noncomputable section

variable {a c f g : Row} {n i j k q b m : ℕ} {x : ℝ}

def idx (q : ℕ) (a : Row) : ℕ → ℕ
  | 0 => 0
  | n+1 => q * idx q a n + a (n+1)

lemma idx_eq (ha : Digits q a) (hc : Digits q c) (n : ℕ) :
    idx q a n = idx q c n ↔ cut n a = cut n c := by
  induction n with
  | zero =>
    rw [idx,idx,cut_eq]
    exact iff_of_true rfl (fun i hi => by rw [Nat.eq_zero_of_le_zero hi, ha.1, hc.1])
  | succ n ih =>
    rw [idx,idx]
    constructor
    · intro h
      have h' : idx q a n = idx q c n := by
        rcases lt_trichotomy (idx q a n) (idx q c n) with hl|he|hl
        · have hp := Nat.mul_le_mul_left q (Nat.succ_le_of_lt hl)
          rw [Nat.mul_succ] at hp
          have := ha.2 (n+1)
          omega
        · exact he
        · have hp := Nat.mul_le_mul_left q (Nat.succ_le_of_lt hl)
          rw [Nat.mul_succ] at hp
          have := hc.2 (n+1)
          omega
      rw [h'] at h
      apply cut_eq.mpr
      intro i hi
      rcases eq_or_lt_of_le hi with rfl|hl
      · exact Nat.add_left_cancel h
      · exact cut_eq.mp (ih.mp h') i (by omega)
    · intro h
      rw [cut_eq] at h
      rw [ih.mpr (cut_eq.mpr fun i hi => h i (by omega)),h _ le_rfl]

lemma idx_rem (hq : 2 ≤ q) (ha : Digits q a) (n : ℕ) :
    (q:ℝ)^n * code q a = idx q a n + remainder q a n := by
  induction n with
  | zero => simp [code,idx]
  | succ n ih =>
    rw [pow_succ',mul_assoc,ih,mul_add,rem_step hq ha,idx]
    push_cast
    ring

def cell (q : ℕ) (a : Row) (n : ℕ) : Set ℝ :=
  Set.Icc ((idx q a n:ℝ) * scale q n) (((idx q a n:ℝ) + 1) * scale q n)

lemma in_cell (hq : 2 ≤ q) (ha : Digits q a) (n : ℕ) : code q a ∈ cell q a n := by
  have hp : 0 < (q:ℝ) := by linarith [one_lt hq]
  have h := (rem_bounds hq ha n).2
  rw [div_self (by linarith [one_lt hq] : (q:ℝ)-1 ≠ 0)] at h
  have he := idx_rem hq ha n
  rw [cell,Set.mem_Icc,scale,mul_one_div,mul_one_div,div_le_iff₀ (by positivity),
    le_div_iff₀ (by positivity)]
  rw [mul_comm (code q a)]
  constructor <;> linarith

lemma in_cell_of (hq : 2 ≤ q) (ha : Digits q a) (hc : Digits q c) (he : cut n a = cut n c) :
    code q a ∈ cell q c n := by
  have h := in_cell hq ha n
  unfold cell at *
  rwa [(idx_eq ha hc n).mpr he] at h

lemma cell_size (_hq : 2 ≤ q) (a : Row) (n : ℕ) :
    Metric.ediam (cell q a n) = ENNReal.ofReal (scale q n) := by
  rw [cell,Real.ediam_Icc]
  congr 1
  ring

lemma cell_vol (_hq : 2 ≤ q) (a : Row) (n : ℕ) :
    volume (cell q a n) = ENNReal.ofReal (scale q n) := by
  rw [cell,Real.volume_Icc]
  congr 1
  ring

def nearby (q n : ℕ) (z : ℝ) : Finset Row :=
  (words q n).filter fun a => z-2*scale q n ≤ idx q a n * scale q n ∧
    idx q a n * scale q n ≤ z+scale q n

lemma near (hq : 2 ≤ q) (ha : Digits q a) (h : dist (code q a) x ≤ scale q n) :
    cut n a ∈ nearby q n x := by
  apply mem_filter.mpr
  have hc := in_cell_of hq ha (ha.cut n) (cut_cut le_rfl a).symm
  rw [cell,Set.mem_Icc] at hc
  rw [Real.dist_eq,abs_le] at h
  exact ⟨ha.mem n,by constructor <;> linarith⟩

lemma near_size (hq : 2 ≤ q) (n : ℕ) (z : ℝ) : (nearby q n z).card ≤ 4 := by
  apply pack _ (fun a => (idx q a n:ℝ) * scale q n) (x:=z-2*scale q n) (scale_pos hq n) 3
  · intro a ha
    have h := (mem_filter.mp ha).2
    norm_num
    constructor <;> linarith
  · intro a ha d hd h₁ h₂
    have hq' : 0 < q := by omega
    have wa := (mem_filter.mp ha).1
    have wd := (mem_filter.mp hd).1
    have he : idx q a n = idx q d n := by
      have add (y : ℝ) : y * scale q n + scale q n = (y+1)*scale q n := by ring
      rw [add, mul_lt_mul_iff_left₀ (scale_pos hq n)] at h₁ h₂
      have h₃ : idx q a n < idx q d n + 1 := by exact_mod_cast h₁
      have h₄ : idx q d n < idx q a n + 1 := by exact_mod_cast h₂
      omega
    have h := (idx_eq ((mem_words hq').mp wa).1 ((mem_words hq').mp wd).1 n).mp he
    rwa [cut_word hq' wa,cut_word hq' wd] at h

end
end NormalLambert
