module
public import Carries.Exception
public import Carries.Isolation

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open MeasureTheory
open scoped Classical

variable {b q J s : ℕ} {H T t g : Cut → ℤ} {u v : Cut}

lemma forced (hb : 2 ≤ b) (hq : 0 < q) (hg : Cyl J g) (hv : Same J u v)
    (ha : Alone (disagree t g) s u v) (h1 : obey b q H T (8*s) u)
    (h2 : obey b q H T (8*s) v) (hu : noise H t T s u < 1) (hw : noise H t T s v < 1) :
    False := by
  obtain ⟨i,hi,hj,hk,hl⟩ := ha
  obtain ⟨au,bu,cu⟩ := quiet hu
  obtain ⟨av,bv,cv⟩ := quiet hw
  let Δ := fun j : ℕ => H (u+j) - H (v+j)
  have he (j : ℕ) (hj' : j < 8*s) : Δ (j+1) = b*Δ j ↔ j ≠ i := by
    have htv : t (v + ↑(j+1:ℕ)) = g (v + ↑(j+1:ℕ)) := not_ne_iff.mp (hl j hj')
    have heq : t (u + ↑(j+1:ℕ)) = t (v + ↑(j+1:ℕ)) ↔ j ≠ i := by
      rw [htv,← hg (hv.add _)]
      exact not_ne_iff.symm.trans (not_congr (hk j hj'))
    unfold Δ
    rw [h1 j hj',h2 j hj',← cu j hj',← cv j hj',← heq]
    constructor
    · intro h
      apply mul_left_cancel₀ (show (q:ℤ) ≠ 0 by positivity)
      linarith
    · intro h; rw [h]; ring
  have h := isolated_step (Δ := Δ) hb hi hj (fun j h => (he j h).mpr)
    (low_diff au av) (low_diff bu bv)
  exact (he i (by omega)).mp h rfl

theorem Rec.score_le (h : Rec b q H T) (hb : 2 ≤ b) (hq : 0 < q)
    (hg : Cyl J g) (s i : ℕ) (hh : Measurable H) (ht : Measurable t) (hT : Measurable T)
    (hi : Integrable (score (disagree t g) s (J*(i:Cut))) μ) :
    (∫ u, score (disagree t g) s (J*(i:Cut)) u ∂μ) ≤
    2*(8*s*μ.real (disagree t T) + 2*μ.real (high H s)) := by
  let w := J*(i:Cut)
  obtain ⟨hn,hv⟩ := noise_mean hh ht hT s
  obtain ⟨hn',he⟩ := shift_mean_aux hn w
  rw [← hv,two_mul]
  conv_rhs => rhs; rw [← he]
  rw [← integral_add hn hn']
  apply integral_mono_ae hi (hn.add hn')
  have ha := h.steps (8*s)
  filter_upwards [ha,(measurePreserving_add_right μ w).quasiMeasurePreserving.ae ha] with u hu hv'
  change score (disagree t g) s w u ≤ noise H t T s u + noise H t T s (u+w)
  have hp := noise_nn H t T s u
  have hr := noise_nn H t T s (u+w)
  by_contra! hlt
  obtain ⟨ha',hb'⟩ := score_pos (lt_of_le_of_lt (add_nonneg hp hr) hlt)
  exact forced hb hq hg (fun h => (same_add_mul (dvd_refl J) u (i:Cut) h).symm)
    ha' hu hv' (by linarith) (by linarith)

end Carries
