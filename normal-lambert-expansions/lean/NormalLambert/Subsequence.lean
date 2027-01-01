module
public import NormalLambert.Fluctuation

@[expose] public section
namespace NormalLambert
open Finset Filter MeasureTheory LargeBases
open scoped Classical Topology
noncomputable section

variable {b k T L Y s o a n r : ℕ} {f : Sample} {ε : ℝ} {x z : ℝ} {d c : Row}

def AtCode (b k : ℕ) (x z : ℝ) (d c : Row) :=
  Digits b d ∧ Digits k c ∧ value (joinRow b d c) b = x ∧ code (b*k) (joinRow b d c) = z

lemma sum_drop {U V : Finset ℕ} (hu : U ⊆ V) {g : ℕ → ℝ} (hg : ∀ i, |g i| ≤ 1) :
    |∑ i ∈ V, g i| ≤ ((V \ U).card:ℝ) + |∑ i ∈ U, g i| := by
  rw [← sum_sdiff hu]
  apply (abs_add_le _ _).trans
  apply add_le_add_left
  apply (abs_sum_le_sum_abs _ _).trans
  simpa using sum_le_sum (s:=V \ U) (fun i _ => hg i)

lemma tested (hf : LocalTest s f) (h : Scale T L Y s o)
    (hre : ∀ n < 3*T^8, predict b (T^6) L x (cut (T^6) d) c n = d n)
    {P : Row → Row} (hP : Initial (T^6) P) (hp : P c = cut (T^6) d)
    (hn : n < T^8) :
    trial b (T^6) L x P f n (cut (3*T^8) c) = f d c n := by
  have := h.facts
  unfold trial
  rw [hP _ c (fun i hi => cut_le (by omega)),hp]
  apply hf.agree
  intro j hj
  rw [predict_congr (d:=c) (M:=3*T^8) (by omega)
    (fun i hi => cut_le hi) (by omega),hre _ (by omega),cut_le (by omega)]
  exact ⟨rfl,rfl⟩

lemma sparse_subsequence (hb : 2 ≤ b) (hk : 2 ≤ k) (ho : o < s)
    (hf : LocalTest s f) (he : 0 < ε) (ha : CanAverage b k s o a f ε) (x : ℝ) :
    ∃ r : ℕ, 0 < r ∧ ∀ᵐ z ∂critical b k, ∀ d c, AtCode b k x z d c →
      ∀ᶠ t : ℕ in atTop, |∑ n ∈ range (t^r), f d c n| ≤ 4*ε*(t^r:ℝ) := by
  obtain ⟨H,hH⟩ := spacing hb k
  obtain ⟨J,hJ,hscale⟩ := good_scales s H a ho he
  refine ⟨J*8,by positivity,?_⟩
  have hall := ae_all_iff.mpr (small_sum hb hk hf he ha x hJ H)
  filter_upwards [hall,reconstruction hb hk hH x (J*8)] with z hs hr
  intro d c hz
  obtain ⟨hd,hc,hx,hz⟩ := hz
  filter_upwards [hscale,hr,(eventually_all_finset (range (2*(b*k)+1))).mpr
    (fun j _ => hs j)] with t ht ht' hj
  obtain ⟨h,hu⟩ := ht
  let T := t^J
  let U := eligible (t^2) T a o
  have hm : depth H t ≤ T^6 := by have := h.facts;unfold T;omega
  have hre := ht' d c hd hc hx hz (T^6) hm
  rw [pow_mul] at hre
  obtain ⟨j,hj',hp⟩ := has_pick hb hk hd hc hx (T^6)
  have hsmall := hj j hj' h d c hd hc hx hz
  have hsub : U ⊆ range (T^8) := filter_subset _ _
  have htest := sum_congr (s₁:=U) rfl (fun n hn =>
    tested hf h hre (pick_initial b k x _ j) hp (mem_range.mp (hsub hn)))
  rw [htest] at hsmall
  rw [pow_mul,pow_mul (t:ℝ),← Nat.cast_pow t J]
  apply (sum_drop hsub (fun n => hf.bound d c n)).trans
  rw [← Nat.cast_pow t J] at hu
  exact (add_le_add hu hsmall.le).trans_eq (by ring)

lemma fill_powers (hr : 0 < r) (he : 0 < ε) {g : ℕ → ℝ} (hg : ∀ n, |g n| ≤ 1)
    (hp : ∀ᶠ t : ℕ in atTop, |∑ n ∈ range (t^r), g n| ≤ 4*ε*(t^r:ℝ)) :
    ∀ᶠ N : ℕ in atTop, |(∑ n ∈ range N, g n) / N| ≤ 5*ε := by
  have hlim : Tendsto (fun t : ℕ => (1 + 1/(t:ℝ))^r) atTop (𝓝 1) := by
    simpa using ((tendsto_const_nhds (x:=(1:ℝ))).add tendsto_one_div_atTop_nhds_zero_nat).pow r
  obtain ⟨B,hB⟩ := eventually_atTop.1
    (hp.and (hlim.eventually (gt_mem_nhds (show (1:ℝ) < 1+ε by linarith))))
  filter_upwards [eventually_ge_atTop ((B+1)^r)] with N hN
  have hx : ∃ t : ℕ, N < t^r := ⟨N+1, (Nat.lt_succ_self _).trans_le (Nat.le_self_pow hr.ne' _)⟩
  let t := Nat.find hx - 1
  have hl : B+1 < Nat.find hx := by
    by_contra! hle
    exact (Nat.find_spec hx).not_ge ((Nat.pow_le_pow_left hle r).trans hN)
  have hl' : t+1 = Nat.find hx := by unfold t;omega
  have ht : B < t := by omega
  have hlow : t^r ≤ N := le_of_not_gt (Nat.find_min hx (by omega : t < Nat.find hx))
  have hhigh : N < (t+1)^r := by rw [hl'];exact Nat.find_spec hx
  obtain ⟨hg',hε⟩ := hB t ht.le
  have ht0 : (0:ℝ) < t := by exact_mod_cast (by omega : 0 < t)
  have hcast : (t:ℝ)^r ≤ N := by exact_mod_cast hlow
  have hN0 := lt_of_lt_of_le (pow_pos ht0 r) hcast
  have hup : (N:ℝ) ≤ (1+ε)*(t:ℝ)^r := by
    calc
      _ ≤ ((t:ℝ)+1)^r := by exact_mod_cast hhigh.le
      _ = (1+1/(t:ℝ))^r * (t:ℝ)^r := by rw [← mul_pow];congr 1;field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hε.le (by positivity)
  have hsub := range_mono hlow
  have h := sum_drop hsub hg
  rw [card_sdiff_of_subset hsub,card_range,card_range,Nat.cast_sub hlow,Nat.cast_pow] at h
  rw [abs_div,abs_of_pos hN0,div_le_iff₀ hN0]
  linarith only [h,hg',hup,mul_le_mul_of_nonneg_left hcast he.le]

def Vanishes (b k : ℕ) (x : ℝ) (f : Sample) :=
  ∀ᵐ z ∂critical b k, ∀ d c, AtCode b k x z d c →
    Tendsto (fun N : ℕ => (∑ n ∈ range N, f d c n) / N) atTop (𝓝 0)

lemma vanishing (hb : 2 ≤ b) (hk : 2 ≤ k) (ho : o < s) (hf : LocalTest s f)
    (ha : ∀ ε : ℝ, 0 < ε → ∃ a, CanAverage b k s o a f ε) (x : ℝ) :
    Vanishes b k x f := by
  have aux (i : ℕ) : ∀ᵐ z ∂critical b k, ∀ d c, AtCode b k x z d c →
      ∀ᶠ N : ℕ in atTop, |(∑ n ∈ range N, f d c n)/N| ≤ 5*(1/((i:ℝ)+1)) := by
    have he : 0 < 1/((i:ℝ)+1) := by positivity
    obtain ⟨a,ha'⟩ := ha _ he
    obtain ⟨r,hr,h⟩ := sparse_subsequence hb hk ho hf he ha' x
    filter_upwards [h] with z hz d c ht
    exact fill_powers hr he (fun n => hf.bound d c n) (hz d c ht)
  unfold Vanishes
  filter_upwards [ae_all_iff.mpr aux] with z hz d c ht
  apply Metric.tendsto_nhds.mpr
  intro δ hδ
  obtain ⟨i,hi⟩ := exists_nat_gt (5/δ)
  filter_upwards [hz i d c ht] with N hN
  rw [Real.dist_eq, sub_zero]
  apply hN.trans_lt
  rw [← mul_div_assoc,mul_one,div_lt_iff₀ (by positivity)]
  linarith [(div_lt_iff₀ hδ).mp hi]

end
end NormalLambert
