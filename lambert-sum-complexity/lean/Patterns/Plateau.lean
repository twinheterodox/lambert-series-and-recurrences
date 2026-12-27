module
public import Patterns.Supply

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

namespace Layer
open Real E257
variable {f : ℕ → ℤ} {R s t r a : ℕ} {Z M η : ℝ}
    {B C V : Finset ℕ} {Y : ℕ → ℝ}

def avail (Z : ℝ) (B V : Finset ℕ) : Prop :=
  ∀ p ∈ V, Nat.Prime p ∧ Z < p ∧ p ∉ B

def coeff (f : ℕ → ℤ) (a : ℕ) (V : Finset ℕ) :=
  ∑ d ∈ a.divisors, f (d * ∏ p ∈ V, p)

def hit (f : ℕ → ℤ) (R : ℕ) (Z : ℝ) (B : Finset ℕ) (y : ℝ) (V : Finset ℕ) :=
  avail Z B V ∧ ∃ a ∈ Icc 1 R, (↑(a * ∏ p ∈ V, p) : ℝ) ≤ y ∧ f (a * ∏ p ∈ V, p) ≠ 0

lemma hit.weaken {y : ℝ} (h : hit f R Z B y V) (hc : C ⊆ B) : hit f R Z C y V :=
  ⟨fun p hp => ⟨(h.1 p hp).1,(h.1 p hp).2.1,fun h' => (h.1 p hp).2.2 (hc h')⟩, h.2⟩

lemma hit.least {y : ℝ} (h : hit f R Z B y V) :
    ∃ a ∈ Icc 1 R, (↑(∏ p ∈ V, p) : ℝ) ≤ y ∧ coeff f a V ≠ 0 := by
  classical
  obtain ⟨b,hb,hb',hfb⟩ := h.2
  let S := (Icc 1 R).filter fun d => f (d * ∏ p ∈ V, p) ≠ 0
  have hn : S.Nonempty := ⟨b,mem_filter.mpr ⟨hb,hfb⟩⟩
  let a := S.min' hn
  obtain ⟨ha,hfa⟩ := mem_filter.mp (show a ∈ S from min'_mem _ _)
  have hap : 0 < a := (mem_Icc.mp ha).1
  refine ⟨a,ha,le_trans (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ (mem_Icc.mp hb).1)) hb',?_⟩
  rw [coeff,sum_eq_single_of_mem a (Nat.mem_divisors.mpr ⟨dvd_refl _,hap.ne'⟩)]
  · exact hfa
  intro d hd hda
  have hl := Nat.le_of_dvd hap (Nat.mem_divisors.mp hd).1
  by_contra hne
  have hm : d ∈ S := mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
    hl.trans (mem_Icc.mp ha).2⟩,hne⟩
  exact hda (le_antisymm hl (min'_le _ _ hm))

def slots (s R t j : ℕ) := (s-j)*(R*t*s)

def Rich (f : ℕ → ℤ) (R s t : ℕ) (Z : ℝ) (B : Finset ℕ) (Y : ℕ → ℝ) (j : ℕ) :=
  ∀ C : Finset ℕ, C.card ≤ slots s R t j →
    ∃ V, hit f R Z (B ∪ C) (Y j) V ∧ j < V.card

lemma begin_rich {t₀ : ℕ} (hM : 0 < M) (hz : Z ≤ exp (η * log M))
    (hsize : (R:ℝ)*(3*M) ≤ Y 0)
    (hB : (B.card:ℝ) + slots s R t 0 ≤ M^(η/3))
    (hs : ∀ D : Finset ℕ, (D.card:ℝ) ≤ M^(η/3) →
    ∃ c ∈ Icc 1 R, ∃ E : Finset ℕ, M^(η/4) ≤ E.card ∧
      (∀ e ∈ E, Pool.Piece (Function.support f) D R t₀ η (log M) c e) ∧ Pool.Separated E) :
    Rich f R s t Z B Y 0 := by
  intro C hC
  obtain ⟨a,ha,E,hE,h,_⟩ := hs (B ∪ C) (le_trans (Nat.cast_le.mpr
    ((card_union_le _ _).trans (Nat.add_le_add_left hC _))) (by push_cast; exact hB))
  have hpos : 0 < (E.card:ℝ) := lt_of_lt_of_le (by positivity) hE
  obtain ⟨e,he⟩ := card_pos.mp (Nat.cast_pos.mp hpos)
  have g := h e he
  refine ⟨e.primeFactors,⟨?_,a,ha,?_⟩,card_pos.mpr (Nat.nonempty_primeFactors.mpr g.large)⟩
  · intro p hp
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact ⟨hp,hz.trans_lt (g.rough p hp hd),g.clean p hp hd⟩
  rw [Nat.prod_primeFactors_of_squarefree g.squarefree,Nat.cast_mul]
  have hle := g.bound
  rw [exp_log hM] at hle
  exact ⟨(mul_le_mul (Nat.cast_le.mpr g.stop) hle (by positivity) (by positivity)).trans hsize,
    g.selected⟩

def Limit (f : ℕ → ℤ) (R : ℕ) (Z : ℝ) (B : Finset ℕ) (y : ℝ) (r : ℕ) :=
  ∀ V, hit f R Z B y V → V.card ≤ r

lemma plateau (h : Rich f R s t Z B Y 0)
    (hl : Limit f R Z B (Y s) s) :
    ∃ j < s, Rich f R s t Z B Y j ∧ ∃ C : Finset ℕ,
      C.card ≤ slots s R t (j+1) ∧ Limit f R Z (B ∪ C) (Y (j+1)) (j+1) := by
  by_contra! hno
  have H (j : ℕ) (hj : j ≤ s) : Rich f R s t Z B Y j := by
    induction j with
    | zero => exact h
    | succ j ih =>
      intro C hC
      have H' := hno j hj (ih (by omega)) C hC
      unfold Limit at H'
      push Not at H'
      exact H'
  obtain ⟨V,hV,hbig⟩ := H s le_rfl ∅ (by simp)
  exact hbig.not_ge (hl V (hV.weaken subset_union_left))

structure Family (f : ℕ → ℤ) (a r : ℕ) (Z : ℝ) (B : Finset ℕ)
    (y : ℝ) (E : Finset (Finset ℕ)) : Prop where
  clean : ∀ V ∈ E, avail Z B V
  exactSize : ∀ V ∈ E, V.card = r
  small : ∀ V ∈ E, (↑(∏ p ∈ V, p) : ℝ) ≤ y
  signal : ∀ V ∈ E, coeff f a V ≠ 0
  separate : ∀ V ∈ E, ∀ W ∈ E, V ≠ W → Disjoint V W

theorem extract {j : ℕ} (hj : j < s) (hr : Rich f R s t Z B Y j)
    (hc : C.card ≤ slots s R t (j+1))
    (hY : Y j ≤ Y (j+1)) (hl : Limit f R Z (B ∪ C) (Y (j+1)) (j+1)) (hR : 0 < R) :
    ∃ a ∈ Icc 1 R, ∃ E : Finset (Finset ℕ), E.card = t ∧
      Family f a (j+1) Z (B ∪ C) (Y j) E := by
  have greedy (n : ℕ) (hn : n ≤ R*t) : ∃ E : Finset (Finset ℕ), E.card = n ∧
      (∀ V ∈ E, hit f R Z (B ∪ C) (Y j) V ∧ V.card = j+1) ∧
      ∀ V ∈ E, ∀ W ∈ E, V ≠ W → Disjoint V W := by
    induction n with
    | zero => exact ⟨∅,by simp⟩
    | succ n ih =>
      obtain ⟨E,hE,he,hd⟩ := ih (by omega)
      have hslots : slots s R t (j+1) + R*t*s = slots s R t j := by
        unfold slots
        rw [← Nat.succ_mul,show (s-(j+1)).succ = s-j by omega]
      have hbound : (E.biUnion id).card ≤ R*t*s := by
        refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => s) (fun V hv => ?_)).trans ?_)
        · exact (he V hv).2.le.trans hj
        simpa [hE] using Nat.mul_le_mul_right s (show n ≤ R*t by omega)
      obtain ⟨V,hV,hbig⟩ := hr (C ∪ E.biUnion id)
        ((card_union_le _ _).trans ((Nat.add_le_add hc hbound).trans hslots.le))
      have hv := hV.weaken (union_subset_union_right (subset_union_left : C ⊆ C ∪ E.biUnion id))
      have hd' (W) (hw : W ∈ E) : Disjoint V W := by
        refine disjoint_left.mpr fun p hp hp' => (hV.1 p hp).2.2
          (mem_union_right _ (mem_union_right _ (mem_biUnion.mpr ⟨W,hw,hp'⟩)))
      have hn' : V ∉ E := by
        intro hv'
        have he' := disjoint_self.mp (hd' V hv')
        simp [he'] at hbig
      obtain ⟨a,ha,ha',hf⟩ := hv.2
      have hv' := hl V ⟨hv.1,a,ha,ha'.trans hY,hf⟩
      refine ⟨insert V E,by rw [card_insert_of_notMem hn',hE],?_,?_⟩
      · intro W hw
        rcases mem_insert.mp hw with rfl|hw
        · exact ⟨hv,by omega⟩
        exact he W hw
      intro A hA D hD hne
      rcases mem_insert.mp hA with rfl|hA <;> rcases mem_insert.mp hD with rfl|hD
      · contradiction
      · exact hd' D hD
      · exact (hd' A (mem_insert.mp hA |>.resolve_left hne)).symm
      exact hd A hA D hD hne
  obtain ⟨E,hE,he,hd⟩ := greedy (R*t) le_rfl
  choose! m hm using fun V hv => (he V hv).1.least
  obtain ⟨a,ha,hcard⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (fun V hv => (hm V hv).1) (nonempty_Icc.mpr hR) (n:=t)
    (by rw [hE,Nat.card_Icc,Nat.add_sub_cancel])
  obtain ⟨F,hF,hF'⟩ := exists_subset_card_eq hcard
  have sub : F ⊆ E := hF.trans (filter_subset _ _)
  refine ⟨a,ha,F,hF',fun V hv => (he V (sub hv)).1.1,fun V hv => (he V (sub hv)).2,
    fun V hv => (hm V (sub hv)).2.1,?_,fun V hv W hw => hd V (sub hv) W (sub hw)⟩
  intro V hv
  rw [← (mem_filter.mp (hF hv)).2]
  exact (hm V (sub hv)).2.2

end Layer

end Patterns
