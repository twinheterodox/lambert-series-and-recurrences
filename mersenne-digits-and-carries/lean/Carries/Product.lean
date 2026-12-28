module
public import Carries.Law
public import Carries.Decay

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open Pool
open scoped Classical

lemma one_hit {p : ℕ} (hp : 0 < p) (d : ℕ) (b : ℂ) :
    ∑ m ∈ range p, (if p ∣ m+1+d then b else 0) = b := by
  let f (m : ℕ) := if p ∣ m+1 then b else 0
  have hf : Function.Periodic f p := by
    intro m
    have he : p ∣ m+p+1 ↔ p ∣ m+1 := by
      rw [show m+p+1=m+1+p by omega]
      exact (Nat.dvd_add_iff_left dvd_rfl).symm
    simp only [f,he]
  have h := sample_perm hf hp (Nat.coprime_one_right p) d
  simp only [mul_one] at h
  calc
    _ = ∑ m ∈ range p, f (m+d) := sum_congr rfl fun m _ => by
      rw [show m+1+d = m+d+1 by omega]
    _ = b := by rw [h]; simp [f,← sum_filter,Nat.card_multiples,Nat.div_self hp]

namespace Law
variable {ι G : Type} [Fintype ι] [AddCommGroup G]
  (l : Law ι G) {p : ℕ} {g s : Finset ℕ}

lemma bump_char (hp : l.top < p) (χ : AddChar G ℂ) (m) :
    χ (l.bump p m) = 1 + ∑ i, if p ∣ m+1+l.off i then χ (l.e i)-1 else 0 := by
  by_cases h : ∃ i, p ∣ m+1+l.off i
  · obtain ⟨i,hi⟩ := h
    have hn (j : ι) (hne : j ≠ i) : ¬p ∣ m+1+l.off j := by
      intro hj
      have he := (Nat.modEq_zero_iff_dvd.mpr hj).trans (Nat.modEq_zero_iff_dvd.mpr hi).symm
      exact hne (l.inj ((Nat.ModEq.add_left_cancel' _ he).eq_of_lt_of_lt
        ((l.bound j).trans_lt hp) ((l.bound i).trans_lt hp)))
    rw [bump,sum_eq_single_of_mem i (mem_univ _) (fun j _ h => ite_eq_right (hn j h)),
      sum_eq_single_of_mem i (mem_univ _) (fun j _ h => ite_eq_right (hn j h))]
    simp [hi]
  push Not at h
  simp [bump,h]

lemma prime_mean (hp : l.top < p) (χ : AddChar G ℂ) :
    avg p (fun m => χ (l.bump p m)) = 1 + changeSum l.e χ / (p:ℂ) := by
  have h0 := (Nat.zero_le _).trans_lt hp
  have h1 : (p:ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  simp only [avg,l.bump_char hp χ,sum_add_distrib,sum_const,card_range,nsmul_eq_mul,mul_one]
  rw [sum_comm,add_div,div_self h1]
  simp only [one_hit h0,changeSum]

theorem product_full (hs : Positive s) (hg : primeSet g) (ha : Above l.a g)
    (ht : Above l.top g) (hb : ∀ d ∈ s, Above d g) (χ : AddChar G ℂ) :
    l.full χ (s ∪ g) = l.full χ s * ∏ p ∈ g, (1 + changeSum l.e χ / (p:ℂ)) := by
  induction g using Finset.induction with
  | empty => simp
  | @insert p g hn ih =>
    have hp := hg p (mem_insert_self _ _)
    have hi := ih (hg.mono (subset_insert _ _))
      (fun _ h => ha _ (mem_insert_of_mem h)) (fun _ h => ht _ (mem_insert_of_mem h))
      (fun d hd _ h => hb d hd _ (mem_insert_of_mem h))
    have he : p ∉ s ∪ g := fun h => hn ((mem_union.mp h).resolve_left
      fun e => lt_irrefl p (hb p e _ (mem_insert_self _ _)))
    have hc : p.Coprime (period l.a (s ∪ g)) := by
      apply Nat.Coprime.mul_right (Nat.coprime_of_lt_prime l.pos.ne'
        (ha _ (mem_insert_self _ _)) hp)
      apply Nat.Coprime.prod_right
      intro d hd
      rcases mem_union.mp hd with h|h
      · exact (Nat.coprime_of_lt_prime (hs d h).ne' (hb _ h _ (mem_insert_self _ _)) hp)
      exact (Nat.coprime_primes hp (hg _ (mem_insert_of_mem h))).mpr (by rintro rfl; contradiction)
    rw [union_insert, l.prime_full hp.pos he hc, l.prime_mean (ht _ (mem_insert_self _ _)),
      hi, prod_insert hn]
    ring

end Law

end Carries
