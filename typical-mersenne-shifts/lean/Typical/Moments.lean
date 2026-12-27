module
public import Typical.Words

@[expose] public section

noncomputable section
namespace Typical
open Filter Topology Finset

def q (i : ℕ) := u (i+1)

theorem qgeom (n p : ℕ) (hp : 0 < p) :
    HasSum (fun j => q (n+j) ^ p) (u n ^ p / (2^p - 1)) := by
  simpa only [q,add_assoc,add_comm 1] using geom n p hp

theorem qfull (p : ℕ) (hp : 0 < p) :
    HasSum (fun i => q i ^ p) (1 / (2^p - 1)) := by
  simpa using qgeom 0 p hp

theorem qsum : HasSum q 1 := by
  simpa [show (2:ℝ)-1=1 by norm_num] using qfull 1 (by decide)

theorem qwt : Weights q := ⟨fun _ => up _,qsum.summable⟩

theorem val0 (A : Bits) : value 0 A = mass q A := by
  rw [value,mass]
  apply tsum_congr
  intro i
  simp [pick,w0,q]

lemma mass_le {f g : ℕ → ℝ} (hf : Summable f) (hg : Summable g)
    (h : ∀ i, f i ≤ g i) (A : Bits) :
    mass f A ≤ mass g A := by
  have aux {r : ℕ → ℝ} (hr : Summable r) : Summable (pick r A) := by
    rw [show pick r A = Set.indicator {i | A i = true} r by ext; simp [pick,Set.indicator]]
    exact hr.indicator _
  apply (aux hf).tsum_le_tsum _ (aux hg)
  intro i
  unfold pick
  split <;> simp [h]

lemma missWeight {A : Bits} {i : ℕ} (hi : A i = false) :
    q i ≤ 1 - value 0 A := by
  have ha := qwt.selected A
  have h := (qsum.summable.sub ha).le_tsum i
    (fun j _ => sub_nonneg.mpr (qwt.pick_range A j).2)
  rw [Summable.tsum_sub qsum.summable ha,qsum.tsum_eq] at h
  rw [val0]
  simpa [mass,pick,hi] using h

lemma moment_lower {p : ℕ} (h2 : 2 ≤ p) (A : Bits) :
    1 / (2^p - 1) - (1 - value 0 A)^2 ≤ mass (fun i => q i ^ p) A := by
  have hp : 0 < p := by omega
  have f : Weights (fun i => q i ^ p) :=
    ⟨fun _ => pow_pos (up _) _,(qfull _ hp).summable⟩
  let D := 1 - value 0 A
  have a := qsum.sub (qwt.selected A).hasSum
  have e : D = 1 - ∑' i, pick q A i := by simp [D,val0,mass]
  have l : 1 / (2^p-1) - mass (fun i => q i ^ p) A ≤ D * D := by
    conv => rhs; rhs; rw [e]
    apply hasSum_le _ ((qfull _ hp).sub (f.selected A).hasSum) (a.mul_left D)
    intro i
    simp only [pick]
    split
    · simp
    · rename_i hn
      simp only [sub_zero]
      have hi := missWeight (show A i = false by simpa using hn)
      have qpos : 0 < q i := up _
      refine (pow_le_pow_of_le_one qpos.le (show q i ≤ 1 from u_le _) (by omega : 2 ≤ p)).trans ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right hi qpos.le
  rw [sq]
  exact sub_le_comm.mp l

lemma mass_mul (x : ℝ) (f : ℕ → ℝ) (A : Bits) :
    mass (fun i => x * f i) A = x * mass f A := by
  rw [mass,mass,← tsum_mul_left]
  apply tsum_congr
  intro i
  simp [pick,mul_ite]

theorem moment_bound {p : ℕ} (h2 : 2 ≤ p) {f : ℕ → ℝ} {c : ℝ}
    (lo : ∀ i, q i ^ p ≤ f i) (hi : ∀ i, f i ≤ c * q i ^ p) (A : Bits) :
    Summable f ∧ 1 / (2^p-1) - (1 - value 0 A)^2 ≤ mass f A ∧
      mass f A ≤ c * (1 / (2^p-1)) := by
  have hp : 0 < p := by omega
  have g := qfull p hp
  have a : Weights f := ⟨fun i => (pow_pos (up _) _).trans_le (lo i),
    Summable.of_nonneg_of_le (fun i => (pow_pos (up _) _).le.trans (lo i)) hi
      (g.summable.mul_left c)⟩
  exact ⟨a.sum, (moment_lower h2 A).trans (mass_le g.summable a.sum lo A),
    hasSum_le (fun i => ((a.pick_range A i).2.trans (hi i)))
      (a.selected _).hasSum (g.mul_left c)⟩

end Typical
