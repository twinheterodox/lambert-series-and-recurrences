module
public import Subsum.Couple
public import Subsum.Leak

@[expose] public section

noncomputable section
namespace Subsum
open Finset

open scoped Classical
variable {W m N L y n h J a q : ℕ} {P : ℝ} {A : Finset ℕ} {j : ℤ}

def coords (m L N y : ℕ) := insert 1 (sites m L N y)
def phaseGrid (q L : ℕ) (P : ℝ) (t : ℤ) (i : ℕ) :=
  (2:ℝ)^(i-1)*(t/q-P) + u L/2

def Matches (W m L N y q : ℕ) (A : Finset ℕ) (j : ℤ) :=
  |(j:ℝ)/q-piece A 1 W| ≤ u (m+1) ∧
    ∀ i ∈ coords m L N y, ∃ z : ℤ, |(freq i:ℝ) * (j/q-piece A 1 W) - z| ≤ u (m+1)

theorem match_projects (hw : N+L < W) (hl : L ≤ m)
    (he : Matches W m L N y q A j) (a : ℕ) (P : ℝ) :
    projects {y} m L N (observe W L (phaseGrid q L P (a-j)) (fun _ => false) A)
      (frac q a - P) := by
  intro v hv i hi
  obtain rfl := mem_singleton.mp hv
  have hh := at_site hi
  have hz : Encodes A W (piece A 1 W) := ⟨le_rfl,le_add_of_nonneg_right (up W).le⟩
  obtain ⟨k,hk⟩ := window (L:=L) hz (by omega : 0 < i) (by omega)
  obtain ⟨t,ht⟩ := he.2 i (mem_insert_of_mem hi)
  rw [abs_le,freq,Nat.cast_pow,Nat.cast_ofNat] at ht
  refine ⟨-t-k,?_⟩
  simp only [observe,phaseGrid,frac,Nat.mod_eq_of_lt (by omega : i < W),Bool.false_eq_true,
    ↓reduceIte,Int.cast_sub,Int.cast_neg,Int.cast_natCast,sub_div,abs_le]
  constructor <;> linarith [ustep L,anti (Nat.succ_le_succ hl)]

def alerts (W m L N q y : ℕ) (P : ℝ) (t : ℤ) :=
  suspects (zone W m (P-t/q)) (observe W L (phaseGrid q L P t) (fun _ => false)) m N L {y}

theorem match_marked (hw : N+L < W) (hr : Ready W m L N J 1 h)
    (hn : 2*n ≤ N) (hs : Pack W m L N J n 1 {y}) (hq : 0 < q)
    (hx : Signal m n (frac q a - P)) (ha : A ∈ words W) (he : Matches W m L N y q A j) :
    A ∈ alerts W m L N q y P (a-j) ∧ |((a:ℤ)-j:ℤ) - P*(q:ℝ)| ≤ 3*q := by
  obtain ⟨hh,hu,T,hT⟩ := hx
  have hg := abs_le.mp he.1
  unfold frac at hh hu
  have hl := hr.pre
  constructor
  · refine marked (zone_mem ha hr.fit.le ?_) hT hn hs (match_projects hw (by omega) he a P)
    rw [Int.cast_sub,Int.cast_natCast,sub_div,abs_le]
    constructor <;> linarith [ustep m,up m]
  · have hv : u m ≤ 1 := by simpa [u] using anti (Nat.zero_le m)
    have hb := piece_bounds A 1 W
    have hx' : |((a:ℝ)/q-(j:ℝ)/q)-P| ≤ 3 := abs_le.mpr (by
      constructor <;> linarith [up W,ustep m])
    have hd := mul_le_mul_of_nonneg_right hx' (Nat.cast_nonneg (α:=ℝ) q)
    rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) q),← abs_mul,abs_of_nonneg
      (Nat.cast_nonneg (α:=ℝ) q),sub_mul,← sub_div,div_mul_cancel₀ _ (by positivity)] at hd
    push_cast
    exact hd

end Subsum
