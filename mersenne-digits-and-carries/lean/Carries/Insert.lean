module
public import Carries.Correct
public import Carries.Stages

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open scoped Classical
open Pool
variable {s : Finset ℕ} {X P L : ℕ} {y r c : ℝ}

def Positive (s : Finset ℕ) := ∀ d ∈ s, 0 < d

theorem Positive.span_pos (hs : Positive s) : 0 < span s := prod_pos hs

theorem Positive.rot (hs : Positive s) (hp : span s ∣ P) : Rot (value s) P :=
  value_rot hs (fun _ hd => dvd_trans (dvd_prod_of_mem id hd) hp)

theorem primeSet_positive (hs : primeSet s) : Positive s :=
  fun d hd => (hs d hd).pos

theorem trunc_sum (s : Finset ℕ) (N) :
    truncVal (sums s) N = ∑ d ∈ s, truncVal (test d) N := by
  unfold truncVal
  rw [sum_comm (s := s)]
  simp only [sums,atPos,test,mul_sum]

theorem test_cost (d) (hd : 0 < d) (X : ℕ) :
    mean X (charge (truncVal (test d) (3*X))) ≤ 3/d := by
  apply dyadic_mean hd
  intro i
  unfold test
  split
  · exact Or.inr ⟨by assumption,0,by simp⟩
  exact Or.inl rfl

theorem insert_cost (hs : Positive s) (hx : 0 < X) (y r : ℝ) :
    mean X (err (y+value s) r) ≤ mean X (err y r) + 3*mass s + residue X := by
  let f (d) := charge (truncVal (test d) (3*X))
  apply le_trans (b := mean X (fun m => err y r m + (∑ d ∈ s, f d m) + residue X))
  · refine mean_mono fun m hm => (read_err hs hm.le y r).trans ?_
    rw [trunc_sum]
    apply add_le_add _ le_rfl
    refine (plus_err _ _ _ _).trans (add_le_add le_rfl ?_)
    rw [charge,mul_sum]
    exact fract_sum _ _
  rw [mean_add,mean_add,mean_const hx,mean_sum s X f,mass,mul_sum]
  apply add_le_add _ le_rfl
  apply add_le_add le_rfl
  apply sum_le_sum
  intro d hd
  rw [← mul_div_assoc,mul_one]
  exact test_cost d (hs _ hd) X

theorem shrink_period (h : Rot (y-r) L) (hl : 0 < L) (hp : 0 < P)
    (he : ∀ X, 0 < X → P ∣ X → mean X (err y r) ≤ c + 2*residue X) :
    mean L (err y r) ≤ c := by
  by_contra! hn
  have hε : 0 < (mean L (err y r) - c)/2 := by linarith
  obtain ⟨n,hN⟩ := eventually_atTop.mp (residue_zero.eventually (gt_mem_nhds hε))
  let X := L*(P*(n+1))
  have hx : 0 < X := by unfold X; positivity
  have hs := he X hx (dvd_mul_of_dvd_right (dvd_mul_right _ _) _)
  rw [periodic_mean (f := err y r) h hx (dvd_mul_right L _)] at hs
  have hb : n ≤ X := le_trans (Nat.le_succ _) (le_trans
    (Nat.le_mul_of_pos_left _ hp) (Nat.le_mul_of_pos_left _ hl))
  have hu : residue X < (mean L (err y r)-c)/2 := hN _ hb
  linarith

theorem periodic_error (h : Rot (y-r) L) (hl : 0 < L) (hx : 0 < X) :
    mean X (err y r) ≤ mean L (err y r) + L/(X:ℝ) := by
  simpa only [mul_one] using periodic_upper (f := err y r) h hl hx
    (fun _ => Int.fract_nonneg _) (fun _ => (Int.fract_lt_one _).le)

end Carries
