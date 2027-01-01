module
public import NormalLambert.Subsequence

@[expose] public section
namespace NormalLambert
open Finset
open scoped Classical
noncomputable section

variable {b k T L Y s o a i n u : ℕ} {f : Sample} {g : ℕ → ℝ}

structure TailTest (s p q : ℕ) (f : Sample) : Prop where
  bound : ∀ d c n, |f d c n| ≤ 1
  agree : ∀ d c d' c' n, (∀ j < s, p ≤ j → d (n+1+j) = d' (n+1+j)) →
    (∀ j < s, q ≤ j → c (n+1+j) = c' (n+1+j)) → f d c n = f d' c' n

def coords (Y T v : ℕ) :=
  ((factors Y T v).image fun r => v/r+1).toList

lemma select (h : Scale T L Y s o) (hn : n ∈ eligible Y T a o) :
    let v := n+1+o
    let w := coords Y T v
    a ≤ w.length ∧ w.length ≤ T ∧ w.Nodup ∧
    (∀ u ∈ w, T^6 < u ∧ u ≤ 3*T^8) ∧
    ∀ u ∈ w, ∃ r l, Isolates L r l ∧ T^6 < l ∧ r*l = v ∧ u = l+1 := by
  intro v w
  obtain ⟨hn,hl,ha⟩ := mem_filter.mp hn
  have hn' := mem_range.mp hn
  have he : w.length = (factors Y T v).card := by
    unfold w coords
    rw [length_toList]
    apply card_image_of_injOn
    intro i hi j hj hij
    obtain ⟨_,hi',ei⟩ := h.isolates hl hi
    obtain ⟨_,_,ej⟩ := h.isolates hl hj
    have he : (n+1+o)/i = (n+1+o)/j := Nat.succ.inj hij
    rw [← he] at ej
    exact Nat.eq_of_mul_eq_mul_right (by omega) (ei.trans ej.symm)
  have hsel (u : ℕ) (hu : u ∈ w) :
      ∃ r l, Isolates L r l ∧ T^6 < l ∧ r*l = v ∧ u = l+1 := by
    obtain ⟨r,hr,he'⟩ := mem_image.mp (mem_toList.mp hu)
    obtain ⟨hg,hm,he''⟩ := h.isolates hl hr
    exact ⟨r,v/r,hg,hm,he'',he'.symm⟩
  refine ⟨he.symm ▸ ha,he.le.trans ((card_filter_le _ _).trans (band_card _ _)),
    nodup_toList _,?_,hsel⟩
  intro u hu
  obtain ⟨r,l,hi,hl',he',rfl⟩ := hsel u hu
  have := hi.early
  have := h.facts
  unfold v at he'
  omega

def forced (o : ℕ) (f : Sample) (g : ℕ → ℝ) : Sample :=
  fun d c n => f d c n * g (d (n+1+o))

lemma forced_vanishes (hb : 2 ≤ b) (hk : 2 ≤ k) (ho : o < s)
    (hf : TailTest s (o+1) 0 f) (hg : Centred b g) (hg' : Bounded 1 g) (x : ℝ) :
    Vanishes b k x (forced o f g) := by
  apply vanishing hb hk ho
  · constructor
    · intro d c n
      rw [forced,abs_mul]
      exact (mul_le_mul (hf.bound d c n) (hg' _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    intro d c d' c' n h
    rw [forced,forced,(h o ho).1,hf.agree d c d' c' n
      (fun j hj _ => (h j hj).1) (fun j hj _ => (h j hj).2)]
  intro ε hε
  obtain ⟨a,ha⟩ := mixing hb hk hε
  refine ⟨a,?_⟩
  intro T L Y h x' P hP n hn
  obtain ⟨hlen,hu,hnd,hcoord,hsel⟩ := select h hn
  have hm : L ≤ T^6 := by have := h.facts;omega
  let w := coords Y T (n+1+o)
  let D := fun c => predict b (T^6) L x' (P c) c (n+1+o)
  have hs : Shifts b w D := by
    intro i hi c d he hz
    obtain ⟨r,l,his,hl,hv,rfl⟩ := hsel i hi
    have hp := hP c d (fun i hi => he i (by omega))
    have hx := shift hb hm his hl he x' (P d)
    rw [hz, Nat.cast_zero,sub_zero,hv] at hx
    unfold D
    rw [hp]
    exact Int.natCast_modEq_iff.mp (by rw [Nat.cast_add];exact hx)
  have ht : ∀ i ∈ w, Stable i (trial b (T^6) L x' P f n) := by
    intro i hi c d he
    obtain ⟨r,l,his,hl,hv,rfl⟩ := hsel i hi
    have hp := hP c d (fun i hi => he i (by omega))
    unfold trial
    rw [hp]
    have := h.length
    apply hf.agree
    · intro j hj hj'
      exact after_target b hm his hl he x' (P d) (by omega) (by omega)
    intro j hj _
    have := his.early
    exact he _ (by omega)
  exact ⟨w,hu,hcoord,mixed_test hg hnd hs ht (fun _ => hf.bound _ _ _) (ha _ hlen g hg hg')⟩

def freeTest (o : ℕ) (f : Sample) (g : ℕ → ℝ) : Sample :=
  fun d c n => f d c n * g (c (n+1+o))

lemma free_vanishes (hb : 2 ≤ b) (hk : 2 ≤ k) (ho : o < s)
    (hf : TailTest s s (o+1) f) (hg : Centred k g) (hg' : Bounded 1 g) (x : ℝ) :
    Vanishes b k x (freeTest o f g) := by
  apply vanishing hb hk ho
  · constructor
    · intro d c n
      rw [freeTest,abs_mul]
      exact (mul_le_mul (hf.bound d c n) (hg' _) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    intro d c d' c' n h
    rw [freeTest,freeTest,(h o ho).2,hf.agree d c d' c' n
      (fun j hj _ => (h j hj).1) (fun j hj _ => (h j hj).2)]
  intro ε hε
  refine ⟨0,?_⟩
  intro T L Y h x' P _ n hn
  obtain ⟨hn,hl,_⟩ := mem_filter.mp hn
  have hn' := mem_range.mp hn
  have := h.facts
  let v := n+1+o
  have hs : Shifts k [v] (fun c => c v) := by
    intro i hi c d _ hz
    obtain rfl := List.mem_singleton.mp hi
    simp [hz]
    rfl
  have ht : ∀ i ∈ [v], Stable i (trial b (T^6) L x' P f n) := by
    intro i hi c d he
    obtain rfl := List.mem_singleton.mp hi
    exact hf.agree _ _ _ _ _ (fun j hj hj' => by omega)
      (fun j _ hj' => he _ (by unfold v;omega))
  have hm : Bounded ε (mix k g [v].length) := by
    intro u
    simpa [mix,smooth,hg.zero] using hε.le
  exact ⟨[v],by simp;omega,by simp [v];omega,
    mixed_test hg (by simp) hs ht (fun _ => hf.bound _ _ _) hm⟩

end
end NormalLambert
