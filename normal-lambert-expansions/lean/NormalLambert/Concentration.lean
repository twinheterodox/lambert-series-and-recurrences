module
public import NormalLambert.Gap
@[expose] public section
namespace NormalLambert
open LargeBases Finset Filter
open scoped Classical Topology
noncomputable section
variable {a c f g : Row} {n i j k q b m H t : ℕ} {x : ℝ}

def Spaced (b k H : ℕ) : Prop := 2*(k:ℝ)*scale b H ≤ 1/4

lemma spacing (hb : 2 ≤ b) (k : ℕ) : ∃ H, Spaced b k H := by
  have ht := (scale_small hb).const_mul (2*(k:ℝ))
  rw [mul_zero] at ht
  exact ((ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/4))).mono
    fun _ h => le_of_lt h).exists

def view (k n : ℕ) (U : Set Row) := (words k n).filter fun a =>
  ∃ c ∈ U, Digits k c ∧ cut n c = a

lemma in_view {U : Set Row} (hc : Digits k c) (h : c ∈ U) (n : ℕ) :
    cut n c ∈ view k n U := mem_filter.mpr ⟨hc.mem n,c,h,hc,rfl⟩

lemma delta (b n H : ℕ) (h : cut n a = cut n c)
    (ht : ∀ i, n+1 < i → i ≤ n+1+H → a i = c i) :
    pref b a (n+1+H) - pref b c (n+1+H) =
      ((a (n+1):ℝ) - c (n+1)) * w b (n+1) := by
  induction H with
  | zero =>
    rw [add_zero,pref_step,pref_step,pref_congr (b:=b) (cut_eq.mp h)]
    ring
  | succ H ih =>
    rw [← add_assoc,pref_step,pref_step,ht _ (by omega) (by omega),add_sub_add_right_eq_sub]
    exact ih (fun i h₁ h₂ => ht i h₁ (by omega))

lemma separate (hb : 2 ≤ b) (hk : 2 ≤ k) (hs : Spaced b k H)
    (ha : Digits k a) (hc : Digits k c) (h : cut n a = cut n c)
    (ht : ∀ i, n+1 < i → i ≤ n+1+H → a i = c i)
    (he : value a b - value c b ≤ 4*scale b (n+1+H)) : a (n+1) ≤ c (n+1) := by
  have h₁ := pref_error hb ha.2 (n+1+H)
  have h₂ := pref_error hb hc.2 (n+1+H)
  have h₃ := width_bound hb hk (show 0 < n+1+H by omega)
  have h₄ : (4:ℝ) ≤ 2*k := by
    have : (2:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have h₅ := mul_le_mul_of_nonneg_right h₄ (scale_pos hb (n+1+H)).le
  have h₆ := mul_le_mul_of_nonneg_right (show 2*(k:ℝ)*scale b H ≤ 1/4 from hs)
    (scale_pos hb (n+1)).le
  rw [scale_add b (n+1) H] at h₃ h₅ he
  by_contra! hne
  have hr : (c (n+1):ℝ)+1 ≤ a (n+1) := by exact_mod_cast hne
  have hw : scale b (n+1) < w b (n+1) := w_gt hb (Nat.succ_pos n)
  linarith [delta b n H h ht, mul_le_mul_of_nonneg_right hr (w_pos hb (Nat.succ_pos n)).le,
    scale_pos hb (n+1)]

def Close (b n : ℕ) (U : Set Row) : Prop :=
  ∀ a ∈ U, ∀ c ∈ U, value a b - value c b ≤ 4*scale b n

lemma one_digit (hb : 2 ≤ b) (hk : 2 ≤ k) (hs : Spaced b k H)
    {U : Set Row} (hc : Close b (n+1+H) U)
    (hu : ∀ a ∈ U, ∀ c ∈ U, cut n a = cut n c) :
    (view k (n+1+H) U).card ≤ k^H := by
  have hk' : 0 < k := by omega
  rw [← size_words hk' H]
  apply card_le_card_of_injOn (suffixRow (n+1))
  · intro a ha
    obtain ⟨h,hz⟩ := (mem_words hk').mp (mem_filter.mp ha).1
    refine (mem_words hk').mpr ⟨⟨by simp [suffixRow],fun i => ?_⟩,fun i hi => ?_⟩
    · unfold suffixRow
      split
      · exact hk'
      · exact h.2 _
    · rw [suffixRow,ite_eq_right (by omega : i ≠ 0),hz _ (by omega)]
  · intro p hp d hd he
    obtain ⟨a,ha,h₁,rfl⟩ := (mem_filter.mp hp).2
    obtain ⟨c,hc',h₂,rfl⟩ := (mem_filter.mp hd).2
    have eq := hu a ha c hc'
    have ht (i) (hi : n+1 < i) (hi' : i ≤ n+1+H) : a i = c i := by
      have e := congrFun he (i-(n+1))
      simpa only [suffixRow,ite_eq_right (show i-(n+1) ≠ 0 by omega),
        Nat.add_sub_of_le hi.le,cut_le hi'] using e
    apply cut_eq.mpr
    intro i hi
    rcases lt_trichotomy i (n+1) with hl|rfl|hl
    · exact cut_eq.mp eq i (by omega)
    · exact le_antisymm (separate hb hk hs h₁ h₂ eq ht (hc a ha c hc'))
        (separate hb hk hs h₂ h₁ eq.symm (fun i h h' => (ht i h h').symm) (hc c hc' a ha))
    · exact ht i hl hi

lemma grouped (k n : ℕ) (U : Set Row) (s : Finset Row) (M : ℕ)
    (hu : ∀ a ∈ U, Digits k a → cut m a ∈ s)
    (hh : ∀ p ∈ s, (view k n {a ∈ U | cut m a = p}).card ≤ M) :
    (view k n U).card ≤ s.card * M := by
  refine (card_le_card (t:=s.biUnion fun p => view k n {a ∈ U | cut m a = p})
    ?_).trans (card_biUnion_le.trans ?_)
  · intro a ha
    obtain ⟨c,hc,hd,rfl⟩ := (mem_filter.mp ha).2
    exact mem_biUnion.mpr ⟨_,hu c hc hd,in_view (U:={a ∈ U | cut m a = cut m c}) hd ⟨hc,rfl⟩ _⟩
  · simpa only [sum_const,smul_eq_mul] using sum_le_sum hh

lemma short (hb : 2 ≤ b) (hk : 2 ≤ k) (hs : Spaced b k H)
    {U : Set Row} (hc : Close b (n+(1+H)*t) U)
    (hu : ∀ a ∈ U, ∀ c ∈ U, cut n a = cut n c) :
    (view k (n+(1+H)*t) U).card ≤ k^(H*t) := by
  induction t with
  | zero =>
    simp only [mul_zero,add_zero,pow_zero]
    apply card_le_one.mpr
    intro a ha c hc'
    obtain ⟨p,hp,_,rfl⟩ := (mem_filter.mp ha).2
    obtain ⟨d,hd,_,rfl⟩ := (mem_filter.mp hc').2
    exact hu p hp d hd
  | succ t ih =>
    let m := n+(1+H)*t
    have he : n+(1+H)*(t+1) = m+1+H := by unfold m;ring
    rw [he] at hc ⊢
    have hp : Close b m U := fun a ha c hd =>
      (hc a ha c hd).trans (mul_le_mul_of_nonneg_left (scale_anti hb (by omega)) (by norm_num))
    rw [Nat.mul_succ,pow_add]
    refine (grouped k _ U (view k m U) (k^H) (m:=m) (fun _ h d => in_view d h _) ?_).trans
      (Nat.mul_le_mul_right _ (ih hp))
    intro p _
    exact one_digit hb hk hs (fun a ha c hd => hc a ha.1 c hd.1)
      (fun _ ha _ hd => ha.2.trans hd.2.symm)

end
end NormalLambert
