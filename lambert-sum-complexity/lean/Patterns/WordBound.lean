module
public import Patterns.Positions

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

namespace Words
open E257 Signal Prism
open scoped Classical
variable {A : Set ℕ} {k h m Z a d i b : ℕ}
variable {ι : Type} [Fintype ι] {p : ι → Finset ℕ} {G : Finset (ι → ℕ)}
variable {s : ℕ}

def cost (k m : ℕ) := k+1 + (k*k + bits k m * top k)

theorem one_count (e : Packet a k s p) (hl : (labels p).card ≤ k)
    (hh : h+Ω a ≤ k)
    (hc : ∀ d ∈ Icc 1 (top k), ∀ h : ℕ, h+Ω d ≤ k →
      (family A d h Z).card ≤ 2^bits k m) :
    (codes p A a h Z).card ≤ 2^(k*k + bits k m * top k) := by
  have h' (d : ↥a.divisors) : (family A d.val h Z).card ≤ 2^bits k m := by
    have hd := Nat.dvd_of_mem_divisors d.property
    exact hc _ (mem_Icc.mpr ⟨Nat.pos_of_mem_divisors d.property,
      (Nat.le_of_dvd e.pos hd).trans e.le⟩) _ ((Nat.add_le_add_left (Ω_mono hd e.pos) _).trans hh)
  unfold codes code
  rw [card_product,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,
    Fintype.card_piFinset,pow_add]
  apply Nat.mul_le_mul
  · rw [pow_mul]
    exact (Nat.pow_le_pow_left (show h ≤ 2^k from (by omega : h ≤ k).trans
      Nat.lt_two_pow_self.le) _).trans (Nat.pow_le_pow_right (by positivity) hl)
  · refine (Finset.prod_le_prod (fun d _ => h' d)).trans ?_
    rw [prod_const,card_univ,Fintype.card_coe,← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _
      ((Nat.card_divisors_le_self a).trans e.le))

theorem upper (hz : top k ≤ Z)
    (hc : ∀ d ∈ Icc 1 (top k), ∀ h : ℕ, h+Ω d ≤ k →
      (family A d h Z).card ≤ 2^bits k m) : Cap A Z k s (cost k m) := by
  intro ι _ _ p a e G hG
  by_cases h : G.Nonempty
  · obtain ⟨v,hv⟩ := h
    obtain ⟨R,_,hR,hp,_⟩ := (hG v hv).witness
    have hl : (labels p).card ≤ k := (card_le_card (labels_in hp)).trans (by omega)
    let D := (range (k+1)).filter fun h => h+Ω a ≤ k
    let g (h : ℕ) := (codes p A a h Z).image (decode p a h)
    have hs : G ⊆ D.biUnion g := by
      intro u hu
      obtain ⟨Q,hQ,hQ',hq,he⟩ := (hG u hu).witness
      exact mem_biUnion.mpr ⟨Q.card,mem_filter.mpr ⟨mem_range.mpr (by omega),hQ'⟩,
        (funext he).symm ▸ encoded A hQ e.pos (e.le.trans hz) rfl hq⟩
    apply (card_le_card hs).trans
    apply card_biUnion_le.trans
    apply (sum_le_sum fun h hh => card_image_le.trans
      (one_count e hl (mem_filter.mp hh).2 hc)).trans
    rw [sum_const,smul_eq_mul,cost,pow_add 2 (k+1)]
    exact Nat.mul_le_mul_right _ ((card_filter_le (range (k+1)) (fun h => h+Ω a ≤ k)).trans ((card_range _).le.trans
      Nat.lt_two_pow_self.le))
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty]; exact Nat.zero_le _

theorem word_alternative (h : ∀ Z, top k ≤ Z → ¬ Cap A Z k s (cost k m)) :
    Freedom A k m := by
  by_contra hn
  obtain ⟨Z,hz,hf⟩ := ((eventually_ge_atTop (top k)).and (few hn)).exists
  exact h Z hz (upper hz hf)

#print axioms Patterns.Words.word_alternative
end Words

end Patterns
