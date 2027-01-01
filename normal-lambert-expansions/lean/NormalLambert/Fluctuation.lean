module
public import NormalLambert.Dependence
public import Mathlib.Analysis.PSeries

@[expose] public section
namespace NormalLambert
open Finset Filter MeasureTheory
open scoped Classical ENNReal
noncomputable section

def CanAverage (b k s o a : ℕ) (f : Sample) (ε : ℝ) :=
  ∀ T L Y, Scale T L Y s o → ∀ x P, Initial (T^6) P → ∀ n ∈ eligible Y T a o,
  ∃ w : List ℕ, w.length ≤ T ∧ (∀ u ∈ w, T^6 < u ∧ u ≤ 3*T^8) ∧
    ∀ c, |average k w (trial b (T^6) L x P f n) c| ≤ ε

variable {b k T L Y s o a J : ℕ} {f : Sample} {ε : ℝ} {P : Row → Row}

def rare (k T : ℕ) (U : Finset ℕ) (F : ℕ → Test) (ε : ℝ) :=
  (words k (3*T^8)).filter fun c => 2*ε*(T:ℝ)^8 ≤ |∑ n ∈ U, F n c|

lemma variation (hk : 2 ≤ k) (hf : LocalTest s f) (h : Scale T L Y s o) (he : 0 < ε)
    (ha : CanAverage b k s o a f ε) (x : ℝ) (hP : Initial (T^6) P) :
    let U := eligible Y T a o
    let F := trial b (T^6) L x P f
    (rare k T U F ε).card * scale k (3*T^8) ≤ (160/ε^2) * (1/(T:ℝ)^2) := by
  intro U F
  have ht := h.big
  choose! w hw hu hg using ha T L Y h x P hP
  have hn : U.card ≤ T^8 := (card_filter_le _ _).trans_eq (card_range _)
  have hb : ∀ i ∈ U, ∀ c, |F i c| ≤ 1 := fun _ _ _ => hf.bound _ _ _
  have hc : ∀ i ∈ U, ∀ u ∈ w i, 1 ≤ u ∧ u ≤ 3*T^8 ∧ (affected U F u).card ≤ 40*T^5 := by
    intro i hi u hui
    obtain ⟨h1,h2⟩ := hu i hi u hui
    exact ⟨by omega,h2,h.affected_bound h1 hf hP b a x⟩
  have hh : rare k T U F ε ⊆ outliers k (3*T^8) U w F (ε*(T:ℝ)^8) := by
    intro c hrare
    obtain ⟨hc',hr⟩ := mem_filter.mp hrare
    refine mem_filter.mpr ⟨hc',?_⟩
    let G := fun i => average k (w i) (F i) c
    have hg' : |∑ i ∈ U, G i| ≤ (T:ℝ)^8*ε := by
      apply (abs_sum_le_sum_abs _ _).trans
      apply (sum_le_sum (g:=fun _ => ε) (fun i hi => hg i hi c)).trans
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) he.le
    have ht' : deviation k U w F c = (∑ i ∈ U, F i c) - ∑ i ∈ U, G i :=
      sum_sub_distrib (fun i => F i c) G
    rw [ht']
    linarith only [hr,hg',abs_sub_abs_le_abs_sub (∑ i ∈ U, F i c) (∑ i ∈ U, G i)]
  have ho := outlier_cost k (3*T^8) U w F (by positivity : 0 ≤ ε*(T:ℝ)^8)
  have hq := (mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hh))
    (sq_nonneg _)).trans (ho.trans (second_moment hk hn hb hw hc))
  rw [size_words (by omega)] at hq
  push_cast at hq
  unfold scale
  have hk' : (0:ℝ) < k := by positivity
  have ht' : (0:ℝ) < T := by positivity
  field_simp
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (T:ℝ)^14 by positivity)
  linarith only [hq]

def pick (b k : ℕ) (x : ℝ) (m j : ℕ) (c : Row) : Row :=
  ((options b k x m (cut m c)).toList[j]?).getD (fun _ => 0)

lemma pick_initial (b k : ℕ) (x : ℝ) (m j : ℕ) : Initial m (pick b k x m j) := by
  intro c d he
  rw [pick,pick,cut_eq.mpr he]

lemma has_pick (hb : 2 ≤ b) (hk : 2 ≤ k) {x : ℝ} {d c : Row}
    (hd : Digits b d) (hc : Digits k c) (hx : LargeBases.value (joinRow b d c) b = x)
    (m : ℕ) : ∃ j ∈ range (2*(b*k)+1), pick b k x m j c = cut m d := by
  have hm := mem_toList.mpr (candidate hb hd hc hx m)
  obtain ⟨j,hj,he⟩ := List.getElem_of_mem hm
  have hl := few_options hb hk x m (cut m c)
  rw [← length_toList] at hl
  exact ⟨j,mem_range.mpr (hj.trans_le hl),by rw [pick,List.getElem?_eq_getElem hj,he];rfl⟩

lemma small_sum (hb : 2 ≤ b) (hk : 2 ≤ k) (hf : LocalTest s f) (he : 0 < ε)
    (ha : CanAverage b k s o a f ε) (x : ℝ) (hJ : 1 ≤ J) (H j : ℕ) :
    ∀ᵐ z ∂critical b k, ∀ᶠ t : ℕ in atTop,
      let T := t^J
      let L := depth H t
      Scale T L (t^2) s o →
      ∀ d c, Digits b d → Digits k c → LargeBases.value (joinRow b d c) b = x →
        code (b*k) (joinRow b d c) = z →
      |∑ n ∈ eligible (t^2) T a o,
        trial b (T^6) L x (pick b k x (T^6) j) f n (cut (3*T^8) c)| < 2*ε*(T:ℝ)^8 := by
  let C := 2*((b*k:ℕ):ℝ)+1
  let bad := fun (t : ℕ) => if Scale (t^J) (depth H t) (t^2) s o then
    slice b k x (cylinders (3*(t^J)^8)
      (rare k (t^J) (eligible (t^2) (t^J) a o)
        (trial b ((t^J)^6) (depth H t) x (pick b k x ((t^J)^6) j) f) ε))
    else ∅
  have hv : Summable (fun t : ℕ => C*(160/ε^2)*(1/(t:ℝ)^2)) :=
    (Real.summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left _
  have hu : ∀ t, critical b k (bad t) ≤ ENNReal.ofReal (C*(160/ε^2)*(1/(t:ℝ)^2)) := by
    intro t
    dsimp only [bad]
    split
    next h =>
      refine (slice_bound hb hk x _ _).trans (ENNReal.ofReal_le_ofReal ?_)
      have ha' := variation hk hf h he ha x (pick_initial b k x ((t^J)^6) j)
      rw [mul_assoc,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply ha'.trans
      have ht : 0 < t := by
        by_contra! ht
        have := h.big
        simp [Nat.eq_zero_of_le_zero ht,zero_pow (by omega : J ≠ 0)] at this
      exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.le_self_pow (by omega : J ≠ 0) t) 2))
        (by positivity)
    simp
  filter_upwards [eventual_avoid hv (fun t => by unfold C;positivity) hu] with z hz
  filter_upwards [hz] with t ht
  intro T L h d c hd hc hx hz'
  apply lt_of_not_ge
  intro hbad
  apply ht
  rw [show bad t = _ from ite_eq_left h]
  exact ⟨d,c,hd,hc,hx,mem_filter.mpr ⟨hc.mem _,hbad⟩,hz'⟩

end
end NormalLambert
