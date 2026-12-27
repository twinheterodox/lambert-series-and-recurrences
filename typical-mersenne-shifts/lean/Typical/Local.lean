module
public import Typical.Fixed
public import Typical.Atlas

@[expose] public section

noncomputable section
namespace Typical
open Filter Topology Finset

lemma thin.mono {S T : Set ℝ} (h : thin S) (k : T ⊆ S) : thin T :=
  (dimH_mono k).trans h

lemma thin_union {S T : Set ℝ} (h : thin S) (k : thin T) : thin (S ∪ T) := by
  unfold thin
  rw [dimH_union]
  exact max_le h k

lemma thin_cover {ι : Type} {I : Set ι} {S : Set ℝ} (hc : I.Countable)
    (s : ι → Set ℝ) (h : ∀ i ∈ I, thin (s i)) (hs : ∀ t ∈ S, ∃ i ∈ I, t ∈ s i) :
    thin S := by
  have a : thin (⋃ i ∈ I, s i) := by
    unfold thin
    rw [dimH_bUnion hc]
    exact iSup₂_le h
  exact a.mono fun t ht => Set.mem_iUnion.mpr
    (let ⟨i,hi,he⟩ := hs t ht; ⟨i,Set.mem_iUnion.mpr ⟨hi,he⟩⟩)

lemma thin_local {S : Set ℝ}
    (h : ∀ t ∈ S, ∃ U ∈ 𝓝 t, thin (S ∩ U)) : thin S := by
  obtain ⟨I,hi,he⟩ := enumerate S (fun U : Set ℝ => fun v => v ∈ U ∧ thin (S ∩ U)) (by
    intro t ht
    obtain ⟨U,hu,hk⟩ := h t ht
    exact ⟨U,Eventually.mono hu (fun _ hv _ => ⟨hv,hk⟩)⟩)
  let s := fun U : Set ℝ => {t ∈ S ∩ U | thin (S ∩ U)}
  apply thin_cover hi s
  · intro i _
    by_cases a : thin (S ∩ i)
    · exact a.mono fun _ h => h.1
    · have e : s i = ∅ := by ext; simp [s,a]
      rw [e]; simp [thin]
  · intro t ht
    obtain ⟨U,hu,hv,hk⟩ := he t ht
    exact ⟨U,hu,⟨ht,hv⟩,hk⟩

lemma local_bounds {t : ℝ} {g : ℝ → ℝ} (h : AnalyticAt ℝ g t) (hn : deriv g t ≠ 0) :
    ∃ V ∈ 𝓝 t, ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ moving g V c ∧
      ∀ x ∈ V, ∀ y ∈ V, |g x - g y| ≤ C * |x-y| := by
  let d := |deriv g t|
  have a : 0 < d := abs_pos.mpr hn
  have k := h.hasStrictDerivAt.hasStrictFDerivAt.isLittleO.def (half_pos a)
  obtain ⟨r,hr,hd⟩ := Metric.eventually_nhds_iff.mp k
  let V := Metric.ball t r
  have b (x : ℝ) (hx : x ∈ V) (y : ℝ) (hy : y ∈ V) :
      d/2 * |x-y| ≤ |g x - g y| ∧ |g x - g y| ≤ (d+d) * |x-y| := by
    have e := hd (y:=(x,y)) (by rw [Prod.dist_eq]; exact max_lt hx hy)
    change ‖g x - g y - (x-y) * deriv g t‖ ≤ d/2 * ‖x-y‖ at e
    simp only [Real.norm_eq_abs] at e
    have f := abs_abs_sub_abs_le (g x - g y) ((x-y)*deriv g t)
    rw [abs_mul] at f
    have j := abs_le.mp (f.trans e)
    unfold d at *
    constructor <;> linarith only [j.1,j.2,mul_nonneg a.le (abs_nonneg (x-y))]
  exact ⟨V,Metric.ball_mem_nhds t hr,d/2,d+d,half_pos a,by linarith,
    fun x hx y hy => (b x hx y hy).1,fun x hx y hy => (b x hx y hy).2⟩

lemma flat {t : ℝ} {g : ℝ → ℝ} (h : AnalyticAt ℝ g t) (hz : ∀ᶠ x in 𝓝 t, deriv g x = 0) :
    ∀ᶠ x in 𝓝 t, g x = g t := by
  obtain ⟨r,hr,hv⟩ := Metric.eventually_nhds_iff.mp (hz.and h.eventually_analyticAt)
  have he : DifferentiableOn ℝ g (Metric.ball t r) :=
    fun _ hx => (hv hx).2.differentiableAt.differentiableWithinAt
  exact Eventually.mono (Metric.ball_mem_nhds t hr) fun _ hx =>
    Metric.isOpen_ball.is_const_of_deriv_eq_zero (convex_ball _ _).isPreconnected
      he (fun _ hy => (hv hy).1) hx (Metric.mem_ball_self hr)

end Typical
