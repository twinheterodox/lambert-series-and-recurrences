module
public import NormalLambert.Bounds
public import NormalLambert.Reading

@[expose] public section
namespace NormalLambert
open LargeBases E257 E257.Sieve Finset Filter Real
noncomputable section
open scoped Classical
variable {s : Bool → ℕ} {x J H b M W a d : ℕ} {f g : ℕ → ℕ}

/-- Read all large divisors in the two short windows, independently
of the values of the records. -/
theorem observe (hg : Grid s W H) (hh : 0 < H) :
    ∃ B : ℕ, ∀ N : ℕ, ∃ (L : Finset ℕ) (x : ℕ), L.card ≤ B ∧ (∀ n ∈ L, N < n) ∧
      Good s W H x ∧ ∀ f : ℕ → ℕ, (∀ n ∈ L, f n = 0) →
        ∀ i j, 0 < j → j ≤ H → F f (cutAt s W x i + j) = F f (part s W j i) := by
  let U := (univ : Finset Bool) ×ˢ Icc 1 H
  refine ⟨∑ u ∈ U, (part s W u.2 u.1).divisors.card * 2^count H,fun N => ?_⟩
  obtain ⟨T,⟨S,ht⟩,hz⟩ := ((hg.trial hh 1).and ((rises hh).eventually
    (eventually_ge_atTop (N:ℝ)))).exists
  obtain ⟨x,hx,hgood⟩ := ht.some hh
  let obs (u : Bool × ℕ) := (cutAt s W x u.1 + u.2).divisors.filter (N < ·)
  refine ⟨U.biUnion obs,x,card_biUnion_le.trans (sum_le_sum ?_),?_,hgood,?_⟩
  · rintro ⟨i,j⟩ hu
    obtain ⟨hj,hj'⟩ := mem_Icc.mp (mem_product.mp hu).2
    have hr := ht.cof hx i hj hj' le_rfl
    apply (card_filter_le _ _).trans
    dsimp only
    rw [split_at]
    refine le_trans ?_ (Nat.mul_le_mul_left _ hr.card)
    have h := tau_mul (part s W j i) (rest s W j x i)
    unfold tau at h
    exact_mod_cast h
  · intro n hn
    obtain ⟨u,_,hu⟩ := mem_biUnion.mp hn
    exact (mem_filter.mp hu).2
  intro f hf i j hj hj'
  have hr := ht.cof hx i hj hj' le_rfl
  have hp := part_pos s W i hj
  rw [split_at,← deposit hp hr.pos]
  suffices fresh f (part s W j i) (rest s W j x i) = 0 by rw [this,zero_add]
  by_contra! h
  obtain ⟨c,hc,w,hw,hw',hfw⟩ := fresh_pos hp hr.pos (Nat.pos_of_ne_zero h)
  have hn : N < w := by
    exact_mod_cast hz.trans_lt ((hr.of_dvd (Nat.dvd_of_mem_divisors hw)).large hw')
  apply hfw.ne'
  apply hf
  refine mem_biUnion.mpr ⟨(i,j),mem_product.mpr ⟨mem_univ _,mem_Icc.mpr ⟨hj,hj'⟩⟩,
    mem_filter.mpr ⟨?_,hn.trans_le (Nat.le_mul_of_pos_left _ (Nat.pos_of_mem_divisors hc))⟩⟩
  dsimp only
  rw [split_at]
  exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (Nat.dvd_of_mem_divisors hc)
    (Nat.dvd_of_mem_divisors hw), (Nat.mul_pos hp hr.pos).ne'⟩

def Fits (b M J H : ℕ) : Prop :=
  0 < J ∧ J ≤ H ∧ M < b^J ∧ 2 * err b (budget*M) H * (b : ℝ)^J < 1

theorem choose_window (hb : 2 ≤ b) (M : ℕ) : ∃ J H, Fits b M J H := by
  obtain ⟨J,hj⟩ := pow_unbounded_of_one_lt (M+1) (show 1 < b from hb)
  have hJ : 0 < J := Nat.pos_of_ne_zero (by intro he; simp [he] at hj)
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (ratio_nn b)
    ((ratio_le hb).trans_lt (by norm_num))
  have ht' := (((ht.comp (tendsto_add_atTop_nat 1)).const_mul
    (4*(budget*(M:ℝ)))).const_mul 2).mul_const ((b:ℝ)^J)
  simp only [mul_zero,zero_mul] at ht'
  obtain ⟨H,hH,h⟩ := ((eventually_ge_atTop J).and
    ((tendsto_order.mp ht').2 1 (by norm_num))).exists
  exact ⟨J,H,hJ,hH,by omega,h⟩

/-- One comparison, now with its error controlled in both directions. -/
theorem Reading.error (r : Reading s W H J d a) (hf : Bound f b M)
    (hj : 0 < J) (hk : J ≤ H) (hg : Good s W H x)
    (he : ∀ i j, 0 < j → j ≤ H → F f (cutAt s W x i + j) = F f (part s W j i)) :
    |tail f b (cutAt s W x true) - tail f b (cutAt s W x false) -
      ((F f d : ℝ) - F f a)/(b:ℝ)^J| ≤ err b (budget*M) H := by
  have core (i k : Bool) : tail f b (cutAt s W x i) - tail f b (cutAt s W x k) -
      ((F f (part s W J i):ℝ) - F f (part s W J k))/(b:ℝ)^J ≤ err b (budget*M) H := by
    have h := budget_pos
    rw [← he i J hj hk,← he k J hj hk]
    refine hf.estimate hj (by positivity) ?_ (fun j hj _ => hf.late hg hj i _)
    intro j h0 h1 hne
    have off (l : Bool) : part s W j l = part s W j false := by
      cases l
      · rfl
      · exact r.away _ h0 h1 hne
    rw [diff,he i j h0 h1,he k j h0 h1,off i,off k,sub_self]
  rw [← r.plus,← r.minus]
  refine abs_le.mpr ⟨?_, core true false⟩
  have h := core false true
  rw [← neg_sub (F f (part s W J true):ℝ) (F f (part s W J false)),neg_div] at h
  linarith only [h]

end
end NormalLambert
