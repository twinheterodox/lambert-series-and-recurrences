module
public import Typical.Clusters

@[expose] public section

noncomputable section
namespace Typical
open Filter Topology Finset

/-- At every point and scale h ≤ 1 a displacement ≤ h gives clearance k h². -/
def holes (S : Set ℝ) := ∃ k : ℝ, 0 < k ∧ k ≤ 1 ∧
  ∀ x h : ℝ, 0 < h → h ≤ 1 → ∃ z, |z-x| ≤ h ∧ ∀ y ∈ S, k*h^2 ≤ |y-z|

lemma empty_holes : holes ∅ :=
  ⟨1,one_pos,le_rfl,fun x _ hh _ => ⟨x,by simpa using hh.le,by simp⟩⟩

lemma level {p : ℕ} (hp : 0 < p) {M h : ℝ} (hm : 0 < M) (hh : 0 < h) (hu : h ≤ 1) :
    ∃ n, M * u n ^ p ≤ h/4 ∧ h ≤ (1 + 4*M*2^p) * u n ^ p := by
  have hx : ∃ n, M * u n ^ p ≤ h/4 :=
    (((u_tends.pow p).const_mul M).eventually (ge_mem_nhds (by
      rw [zero_pow hp.ne',mul_zero]
      positivity : M * (0:ℝ)^p < h/4))).exists
  classical
  refine ⟨Nat.find hx,Nat.find_spec hx,?_⟩
  cases he : Nat.find hx with
  | zero =>
    rw [u_zero,one_pow,mul_one]
    exact hu.trans (le_add_of_nonneg_right (by positivity))
  | succ n =>
    have a := lt_of_not_ge (Nat.find_min hx (show n < Nat.find hx by omega))
    rw [step n,mul_pow] at a
    linarith only [a,pow_pos (up (n+1)) p]

lemma hole_above {T S : Set ℝ} {x t h d : ℝ} (ht : t ∈ T)
    (hx : |t-x| ≤ h/4) (hd : d ≤ h/4) (hp : 0 < d)
    (hts : ∀ y ∈ T, |t-y| ≤ h/4)
    (hsep : ∀ z ∈ T, ∀ y ∈ S, y ∉ T → 2*d ≤ |z-y|) :
    ∃ z, |z-x| ≤ h ∧ ∀ y ∈ S, d ≤ |y-z| := by
  have u : ∀ y ∈ T, y ≤ x+h/2 := by
    intro y hy
    linarith [(abs_le.mp (hts y hy)).1,(abs_le.mp hx).2]
  have b : BddAbove T := ⟨x+h/2,fun _ h => u _ h⟩
  have l := le_csSup b ht
  have r := csSup_le (Set.nonempty_of_mem ht) u
  refine ⟨sSup T + d,abs_le.mpr ⟨by linarith [(abs_le.mp hx).1],by linarith⟩,?_⟩
  intro y hy
  by_contra! he
  obtain ⟨h1,h2⟩ := abs_lt.mp he
  have ne : y ∉ T := fun h => by linarith [le_csSup b h]
  obtain ⟨z,hz,hz'⟩ := exists_lt_of_lt_csSup (Set.nonempty_of_mem ht)
    (show y-2*d < sSup T by linarith)
  exact not_lt.mpr (hsep z hz y hy ne)
    (abs_lt.mpr ⟨by linarith,by linarith [le_csSup b hz]⟩)

lemma from_clusters {S : Set ℝ} {p : ℕ} (hp : 0 < p) (hc : clusters S p) : holes S := by
  obtain ⟨M,D,hm,hd,c⟩ := hc
  let B := 1 + 4*M*2^p
  have hb : 0 < B := by unfold B; positivity
  let k := min (1/4:ℝ) (D/(2*B^2))
  have hk : 0 < k := by unfold k; positivity
  have a : k ≤ 1/4 := min_le_left _ _
  refine ⟨k,hk,by linarith,?_⟩
  intro x h hh hu
  have d : k*h^2 ≤ h/4 := by nlinarith [mul_le_mul_of_nonneg_right a (sq_nonneg h)]
  by_cases he : ∃ t ∈ S, |t-x| ≤ h/4
  · obtain ⟨t,ht,he⟩ := he
    obtain ⟨n,hl,hr⟩ := level hp hm hh hu
    obtain ⟨T,_,hT,hts,hs⟩ := c n t ht
    refine hole_above hT he d (by positivity) (fun _ h => (hts _ h).trans hl) ?_
    intro z hz y hy hn
    apply le_trans _ (hs z hz y hy hn)
    have b := (le_div_iff₀ (by positivity : 0 < 2*B^2)).mp
      (show k ≤ D/(2*B^2) from min_le_right _ _)
    have w := pow_le_pow_left₀ hh.le (show h ≤ B * u n ^ p from hr) 2
    rw [mul_pow] at w
    linarith only [mul_le_mul_of_nonneg_right b (sq_nonneg (u n ^ p)),
      mul_le_mul_of_nonneg_left w hk.le]
  · push Not at he
    exact ⟨x,by simpa using hh.le,fun y hy => d.trans (he y hy).le⟩

lemma group_holes (g : ℝ → ℝ) (d : Data) : holes (group g d) := by
  rcases d with ⟨j,a,b,c,C⟩
  by_cases h : 0 < a ∧ b < 2 ∧ 0 < c ∧ 0 < C
  · exact from_clusters (Nat.succ_pos j) (cluster_bound g j h.1 h.2.1 h.2.2.1 h.2.2.2)
  · have e : group g (j,a,b,c,C) = ∅ := Set.eq_empty_of_forall_notMem
      (fun _ h' => h ⟨h'.1,h'.2.1,h'.2.2.1,h'.2.2.2.1⟩)
    rw [e]
    exact empty_holes

end Typical
