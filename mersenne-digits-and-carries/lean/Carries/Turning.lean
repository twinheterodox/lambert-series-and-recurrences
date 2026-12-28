module
public import Carries.Clean

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory Pool
open scoped Classical

def forward (f : Cut → ℝ) (u : Cut) := f (u+1)
def turn (f : Cut → ℝ) (u : Cut) := wrap (binary (forward f) u)
def phase (s : Finset ℕ) := turn (N s)

variable {s t : Finset ℕ} {L P : ℕ} {y : ℝ} {g : Cut → Phase}

lemma N_shift (s) (m : ℕ) (hs : Positive s) :
    forward (N s) (0 + (m:Cut)) = sums s m := by
  rw [forward,zero_add,← Nat.cast_add_one,N_nat hs]; rfl

lemma read_limit (hs : Positive s) :
    Tendsto (truncVal (sums s)) atTop (𝓝 (value s)) := by
  have ht : Tendsto (fun n : ℕ => ∑ d ∈ s, rest d n) atTop (𝓝 0) := by
    have hh (d) (hd : d ∈ s) : Tendsto (rest d) atTop (𝓝 0) := by
      refine squeeze_zero (fun n => (rest_bounds (hs d hd) n).1)
        (fun n => (rest_bounds (hs d hd) n).2) ?_
      simpa using q_zero.const_mul 2
    simpa using tendsto_finsetSum s hh
  have he : truncVal (sums s) = fun n => value s - ∑ d ∈ s, rest d n := by
    funext n; exact (eq_sub_iff_add_eq.mpr (read_values s hs n).symm)
  rw [he]
  simpa using (tendsto_const_nhds (x := value s)).sub ht

lemma binary_N (hs : Positive s) : binary (forward (N s)) 0 = value s := by
  have hc : Continuous (forward (N s)) :=
    (((size_span s).cyl hs.span_pos).shift 1).cont hs.span_pos
  have hl := (binary_sum hc 0).hasSum.tendsto_sum_nat
  have he : (fun n : ℕ => ∑ i ∈ range n, q (i+1) * forward (N s) (0+(i:Cut))) =
      truncVal (sums s) := by funext n; simp only [fun i => N_shift s i hs,truncVal]
  rw [he] at hl
  exact tendsto_nhds_unique hl (read_limit hs)

@[simp] lemma wrap_N (s u) : wrap (N s u) = 0 := by rw [N_select,wrap_nat]

lemma Size.orbit (hs : Size s L) (hl : 0 < L) : Orbit L (value s) (phase s) := by
  rw [← binary_N (hs.pos hl)]
  exact ((hs.cyl hl).shift 1).orbit hl fun _ => wrap_N _ _

lemma ideal_orbit (hp : 0 < P) (K : ℕ) : Orbit P (K*weight P) (turn (ideal P K)) := by
  have hi (u) : ideal P K u = K * N {P} u := by simp [ideal,N]
  have he : binary (forward (ideal P K)) 0 = K * weight P := by
    have hs : Positive {P} := by simpa [Positive]
    have hh := binary_N hs
    rw [value,sum_singleton] at hh
    rw [← hh,binary,binary,← tsum_mul_left]
    refine tsum_congr fun i => ?_
    rw [forward,hi,forward]; ring
  rw [← he]
  apply ((ideal_cyl P K).shift 1).orbit hp
  intro u
  unfold ideal digit
  split <;> simp

lemma Orbit.enlarge (ho : Orbit P y g) (hl : 0 < L) (hd : P ∣ L) :
    Orbit L y g := ⟨ho.1.mul hl hd,ho.2⟩

lemma Cyl.on_nat {α : Type*} {f g : Cut → α} (hf : Cyl P f) (hg : Cyl P g)
    (hp : 0 < P) (he : ∀ m : ℕ, f m = g m) : f = g := by
  funext u
  exact (hf (same_rep hp u)).trans ((he _).trans (hg (same_rep hp u)).symm)

end Carries
