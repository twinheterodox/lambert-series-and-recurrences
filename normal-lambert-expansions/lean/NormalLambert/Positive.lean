module
public import NormalLambert.Costs
@[expose] public section
namespace NormalLambert
open LargeBases Finset Filter MeasureTheory
open scoped Classical Topology ENNReal NNReal
noncomputable section
variable {a c f g : Row} {n i j k q b m H t d : ℕ} {x z : ℝ}

def lost (b k : ℕ) (x : ℝ) (m : ℕ) (f : Row) : Set ℝ :=
  ⋃ j, imageRow k (holes b k x m f (m+j))

lemma total_cost (hb : 2 ≤ b) (hk : 2 ≤ k) (hs : Spaced b k H) (x : ℝ) (f : Row)
    (hd : (1+H)*d ≤ m) :
    volume (lost b k x m f) ≤ ENNReal.ofReal
    (scale k m * ((1+H:ℕ) * (budget b k:ℝ) * (1-1/(k:ℝ))⁻¹ * scale k d)) := by
  let V (t : ℕ) := ⋃ i ∈ range (1+H), imageRow k (holes b k x m f (m+(i+(1+H)*t)))
  let A := scale k m * ((1+H:ℕ) * (budget b k:ℝ) * scale k d)
  have h : lost b k x m f ⊆ ⋃ t, V t := by
    intro y hy
    obtain ⟨j,hj⟩ := Set.mem_iUnion.mp hy
    refine Set.mem_iUnion.mpr ⟨j/(1+H), Set.mem_biUnion (mem_range.mpr
      (Nat.mod_lt j (show 0 < 1+H by omega))) ?_⟩
    rwa [Nat.mod_add_div]
  have hp : (0:ℝ) < k := by linarith [one_lt hk]
  have ht := (hasSum_geometric_of_lt_one (by positivity : 0 ≤ 1/(k:ℝ))
    ((div_lt_one hp).mpr (one_lt hk))).mul_left A
  have ha : 0 ≤ A := by
    unfold A
    have := scale_pos hk m
    have := scale_pos hk d
    positivity
  refine (measure_mono h).trans ((measure_iUnion_le _).trans ?_)
  have e : scale k m * ((1+H:ℕ) * (budget b k:ℝ) * (1-1/(k:ℝ))⁻¹ * scale k d) =
      A * (1-1/(k:ℝ))⁻¹ := by unfold A;ring
  rw [e,← ht.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) ht.summable]
  apply tsum_le_tsum
  intro t
  refine (union_bound (range (1+H)) (fun i => imageRow k (holes b k x m f (m+(i+(1+H)*t))))
    (V:=V t) (Set.Subset.refl _) (fun i _ => cost hb hk hs x f (t:=d+t) (by
      rw [mul_add];omega))).trans ?_
  rw [card_range,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_eq
  unfold A
  rw [scale_add,div_pow,one_pow]
  unfold scale
  ring

lemma contained (hb : 2 ≤ b) (hk : 2 ≤ k) (ha : Digits b a) (hf : Digits k f)
    (he : ∀ c, Digits k c → cut (m+n) c = cut (m+n) f → enters b m x a c) :
    cell k f (m+n) ⊆ shadow b k (fiber b (b*k) x) ∪ lost b k x m f := by
  intro y hy
  obtain ⟨c,hc,heq,rfl⟩ := cell_full hk hf hy
  by_cases h : ∃ d, Digits b d ∧ value (joinRow b d c) b = x
  · obtain ⟨d,hd,hx⟩ := h
    exact .inl ⟨d,c,hd,hc,⟨_,joined hd hc,hx,rfl⟩,rfl⟩
  right
  obtain ⟨i,hi,p,hp,j,hj,ht⟩ := failure hb hk ha hc (he c hc heq) h
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le hi
  have he' : cut m c = cut m f := cut_eq.mpr (fun i h => cut_eq.mp heq i (by omega))
  exact Set.mem_iUnion.mpr ⟨u,c,⟨he',_,mem_image.mpr ⟨(p,j),mem_product.mpr
    ⟨hp,mem_range.mpr hj⟩,rfl⟩,ht⟩,hc,rfl⟩

lemma interior (hb : 2 ≤ b) (hk : 2 ≤ k) (hx : 0 < x) (hu : x < width b (b*k) 0) :
    ∃ n m a f, Digits b a ∧ Digits k f ∧
      (∀ c, Digits k c → cut (m+n) c = cut (m+n) f → enters b m x a c) ∧
      volume (lost b k x m f) < ENNReal.ofReal (scale k (m+n)) := by
  obtain ⟨H,hs⟩ := spacing hb k
  have hn := (scale_small hb).const_mul ((b:ℝ)* (2*k) * b)
  rw [mul_zero] at hn
  obtain ⟨n,hn'⟩ := (hn.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))).exists
  have hd := (scale_small hk).const_mul ((1+H:ℕ) * (budget b k:ℝ) * (1-1/(k:ℝ))⁻¹)
  rw [mul_zero] at hd
  obtain ⟨d,hd'⟩ := (hd.eventually (gt_mem_nhds (scale_pos hk n))).exists
  have h₁ := (scale_small hb).const_mul 4
  rw [mul_zero] at h₁
  have h₂ := ((scale_small hb).comp (tendsto_add_atTop_nat 1)).div_const 4
  rw [zero_div] at h₂
  obtain ⟨m,hm,hm₁,hm₂,hm₃,hm₄⟩ := ((eventually_gt_atTop 0).and
    ((eventually_ge_atTop ((1+H)*d)).and ((h₁.eventually (gt_mem_nhds zero_lt_one)).and
      ((h₂.eventually (gt_mem_nhds hx)).and (h₂.eventually (gt_mem_nhds (sub_pos.mpr hu))))))).exists
  have ht : b*width b k (m+n) ≤ scale b (m+1)/4 := by
    refine (mul_le_mul_of_nonneg_left (width_bound hb hk (by omega : 0 < m+n))
      (Nat.cast_nonneg (α:=ℝ) b)).trans ?_
    rw [scale_add,← scale_succ hb m]
    linarith [mul_le_mul_of_nonneg_right (le_of_lt hn') (scale_pos hb (m+1)).le]
  obtain ⟨a,f,ha,hf,he⟩ := enter hb hk (le_of_lt hm₂) (le_of_lt hm₃)
    (le_of_lt (lt_sub_iff_add_lt'.mp hm₄)) ht
  refine ⟨n,m,a,f,ha,hf,he,(total_cost hb hk hs x f hm₁).trans_lt ?_⟩
  apply ENNReal.ofReal_lt_ofReal_iff (scale_pos hk (m+n)) |>.mpr
  rw [scale_add]
  exact mul_lt_mul_of_pos_left hd' (scale_pos hk m)

theorem dimension (hb : 2 ≤ b) (hk : 2 ≤ k) (hx : 0 < x) (hu : x < width b (b*k) 0) :
    0 < μH[exponent (b*k) k] (fiber b (b*k) x) ∧
    μH[exponent (b*k) k] (fiber b (b*k) x) < ⊤ ∧
    dimH (fiber b (b*k) x) = ENNReal.ofReal (exponent (b*k) k) := by
  have h₁ : 0 < μH[exponent (b*k) k] (fiber b (b*k) x) := by
    by_contra! h
    have hz := shadow_null hb hk (nonpos_iff_eq_zero.mp h)
    obtain ⟨n,m,a,f,ha,hf,he,hl⟩ := interior hb hk hx hu
    have hc := (measure_mono (μ:=volume) (contained hb hk ha hf he)).trans (measure_union_le _ _)
    rw [hz,zero_add,cell_vol hk] at hc
    exact hl.not_ge hc
  have h₂ := upper hb hk x
  let α : ℝ≥0 := ⟨exponent (b*k) k,(exponent_pos (base_mul hb hk) hk).le⟩
  refine ⟨h₁,h₂,?_⟩
  exact (dimH_of_hausdorffMeasure_ne_zero_ne_top (d:=α) h₁.ne' h₂.ne).trans
    (ENNReal.ofReal_coe_nnreal (p:=α)).symm

end
end NormalLambert
