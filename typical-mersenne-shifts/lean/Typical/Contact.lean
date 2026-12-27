module
public import Typical.Jets
public import Typical.Local

@[expose] public section

noncomputable section
namespace Typical
open Filter Topology Finset

def normalized (g : ℝ → ℝ) (j : ℕ) (x : ℝ) := iteratedDeriv j g x / j.factorial

def crossing (A : Bits) (g : ℝ → ℝ) (j : ℕ) (x : ℝ) :=
  moment (j+1) A x - normalized g j x

lemma crossing_eq {g : ℝ → ℝ} {t : ℝ} (A : Bits) (j : ℕ) (ht : t ∈ shifts)
    (hg : AnalyticAt ℝ g t) :
    crossing A g j t =
      iteratedDeriv j ((fun x => value x A) - g) t / j.factorial := by
  rw [iteratedDeriv_sub (analytic_value A ht.2).contDiffAt hg.contDiffAt,jets A j ht,
    sub_div,mul_div_cancel_left₀ _ (by positivity : (j.factorial:ℝ) ≠ 0)]
  rfl

lemma analytic_iter {g : ℝ → ℝ} {t : ℝ} (h : AnalyticAt ℝ g t) (j : ℕ) :
    AnalyticAt ℝ (iteratedDeriv j g) t := by
  induction j with
  | zero => simpa
  | succ j ih => rw [iteratedDeriv_succ]; exact ih.deriv

lemma contact {A : Bits} {t : ℝ} {g : ℝ → ℝ} (ht : t ∈ shifts) (ha : endless A)
    (hb : branch g (t,value t A)) :
    ∃ j, crossing A g j t = 0 ∧ AnalyticAt ℝ (crossing A g j) t ∧
      deriv (crossing A g j) t ≠ 0 := by
  obtain ⟨hg,he,P,hp,h⟩ := hb
  let f := (fun x => value x A) - g
  have hf : AnalyticAt ℝ f t := (analytic_value A ht.2).sub hg
  have ne : ¬ ∀ᶠ x in 𝓝 t, f x = 0 := by
    intro e
    apply no_identity ht.2 ha hp
    filter_upwards [h,e] with x hx k
    rw [sub_eq_zero.mp (show value x A - g x = 0 from k)]
    exact hx
  obtain ⟨j,hj,hd⟩ := finite_contact hf (sub_eq_zero.mpr he.symm) ne
  have e : crossing A g j =ᶠ[𝓝 t] fun x => iteratedDeriv j f x / j.factorial := by
    filter_upwards [isOpen_Ioo.mem_nhds ht,hg.eventually_analyticAt] with x hx hy
    exact crossing_eq A j hx hy
  have h1 := analytic_iter hf j
  have hp : (j.factorial:ℝ) ≠ 0 := by positivity
  refine ⟨j,e.eq_of_nhds.trans (by rw [hj,zero_div]),?_,?_⟩
  · exact (h1.div analyticAt_const hp).congr e.symm
  · rw [e.deriv_eq, (h1.differentiableAt.hasDerivAt.div_const _).deriv]
    exact div_ne_zero hd hp

abbrev Data := ℕ × ℚ × ℚ × ℚ × ℚ

def group (g : ℝ → ℝ) (d : Data) : Set ℝ :=
  let (j,a,b,c,C) := d
  {t | 0 < a ∧ b < 2 ∧ 0 < c ∧ 0 < C ∧ t ∈ Set.Icc (a:ℝ) b ∧
    ∃ A, crossing A g j t = 0 ∧
      ∀ y ∈ Set.Icc (a:ℝ) b,
        |crossing A g j y| ∈ Set.Icc (c * |t-y|) (C * |t-y|)}

lemma grouped {A : Bits} {t : ℝ} {g : ℝ → ℝ} (ht : t ∈ shifts) (ha : endless A)
    (hb : branch g (t,value t A)) : ∃ d, t ∈ group g d := by
  obtain ⟨j,he,hf,hd⟩ := contact ht ha hb
  obtain ⟨V,hv,r,R,hr,hR,hl,hu⟩ := local_bounds hf hd
  obtain ⟨c,hc,hc'⟩ := exists_rat_btwn hr
  obtain ⟨C,hC⟩ := exists_rat_gt R
  have hV : V ∩ shifts ∈ 𝓝 t := inter_mem hv (isOpen_Ioo.mem_nhds ht)
  obtain ⟨l,u,ht',hi⟩ := mem_nhds_iff_exists_Ioo_subset.mp hV
  obtain ⟨a,hl',ha'⟩ := exists_rat_btwn ht'.1
  obtain ⟨b,hb',hu'⟩ := exists_rat_btwn ht'.2
  have h : Set.Icc (a:ℝ) b ⊆ V ∩ shifts :=
    fun _ hy => hi ⟨hl'.trans_le hy.1,hy.2.trans_lt hu'⟩
  have ab := ha'.trans hb'
  have ha0 := (h (Set.left_mem_Icc.mpr ab.le)).2.1
  have hb2 := (h (Set.right_mem_Icc.mpr ab.le)).2.2
  refine ⟨⟨j,a,b,c,C⟩,by exact_mod_cast ha0,by exact_mod_cast hb2,
    by exact_mod_cast hc,by exact_mod_cast hR.trans hC,⟨ha'.le,hb'.le⟩,A,he,?_⟩
  intro y hy
  have m := hl t (mem_of_mem_nhds hv) y (h hy).1
  have n := hu t (mem_of_mem_nhds hv) y (h hy).1
  rw [he,zero_sub,abs_neg] at m n
  exact ⟨(mul_le_mul_of_nonneg_right hc'.le (abs_nonneg _)).trans m,
    n.trans (mul_le_mul_of_nonneg_right hC.le (abs_nonneg _))⟩

end Typical
