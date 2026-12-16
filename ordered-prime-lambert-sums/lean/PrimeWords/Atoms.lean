module

public import PrimeWords.Extract

@[expose] public section
noncomputable section
namespace PrimeWords
open Finset


variable {f : ℕ → ℤ} {R C : ℕ}

theorem Sparse.atom (hf : Sparse f R C) (hi : (Function.support f).Infinite) (N : ℕ) :
    ∃ e, Beyond N e ∧ f e ≠ 0 ∧ contribution f e = f e := by
  classical
  have hw : ∃ e, Beyond N e ∧ f e ≠ 0 := by
    obtain ⟨D,_,hd⟩ := hf.bound N
    obtain ⟨e,he,hg⟩ := hi.exists_gt D
    have hn : f e ≠ 0 := he
    have he' := (hf.composite _ hn).1
    exact ⟨e,⟨by omega,fun p hp => lt_of_not_ge fun hh => hg.not_ge (hd e hn p hp hh)⟩,hn⟩
  let e := Nat.find hw
  obtain ⟨he,hn⟩ : Beyond N e ∧ f e ≠ 0 := Nat.find_spec hw
  refine ⟨e,he,hn,?_⟩
  unfold contribution
  apply sum_eq_single_of_mem e (Nat.mem_divisors.mpr ⟨dvd_refl _,he.1.ne'⟩)
  intro m hm hne
  by_contra h
  have hm' := (Nat.mem_divisors.mp hm).1
  have hlo := (hf.composite m h).1
  exact Nat.find_min hw (lt_of_le_of_ne (Nat.le_of_dvd he.1 hm') hne)
    ⟨⟨by omega,fun p hp => he.2 _ (Nat.primeFactors_mono hm' he.1.ne' hp)⟩,h⟩

theorem Sparse.repeat_weight (hf : Sparse f R C) (hi : (Function.support f).Infinite) :
    ∃ a : ℤ, a ≠ 0 ∧ ∀ N, ∃ e, Beyond N e ∧ f e = a ∧ contribution f e = a := by
  classical
  by_contra! h
  let I := (Icc (-(C:ℤ)) C).erase 0
  have hp (a : ℤ) : ∃ N, ∀ e, a ∈ I → Beyond N e → f e = a → contribution f e ≠ a := by
    by_cases ha : a = 0
    · exact ⟨0,fun _ hm => (mem_erase.mp hm).1 ha |>.elim⟩
    obtain ⟨N,hN⟩ := h a ha
    exact ⟨N,fun e _ => hN e⟩
  choose n hn using hp
  obtain ⟨e,he,hf',hc⟩ := hf.atom hi (I.sup n)
  have hm : f e ∈ I := mem_erase.mpr ⟨hf',mem_Icc.mpr (abs_le.mp (hf.weight _))⟩
  exact hn (f e) e hm (he.weaken (le_sup (f:=n) hm)) rfl hc

theorem Sparse.multiply (hf : Sparse f R C) {a : ℤ} (ha : a ≠ 0)
    (h : ∀ N, ∃ e, Beyond N e ∧ f e = a ∧ contribution f e = a) (N t : ℕ) :
    ∃ P, Beyond N P ∧ #P.primeFactors ≤ R*t ∧ contribution f P = a*t := by
  induction t with
  | zero => exact ⟨1,by simp [Beyond,hf.unit]⟩
  | succ t ih =>
    obtain ⟨P,hP,hc,hw⟩ := ih
    obtain ⟨D,hd,hh⟩ := hf.bound P
    obtain ⟨e,he,hf',hv⟩ := h (D+N)
    have hc' : #e.primeFactors ≤ R := by
      rw [← Nat.toFinset_factors]
      exact (List.toFinset_card_le _).trans (hf.order e (by rwa [hf']))
    refine ⟨P*e,hP.mul (he.weaken (by omega)),?_,?_⟩
    · rw [Nat.primeFactors_mul hP.1.ne' he.1.ne',Nat.mul_succ]
      exact (card_union_le _ _).trans (Nat.add_le_add hc hc')
    rw [hf.separate hP.1 hd hh (he.weaken (by omega)),hw,hv,Nat.cast_succ,mul_add,mul_one]

variable {α : Type} [DecidableEq α] [Finite α] {χ : ℕ → Option α}
  {w : Weights α} {b : ℕ}

theorem Weights.rigidity (hb : 2 ≤ b) (hc : Rich χ) (hf : Sparse f R C)
    (hw : ∀ x ∈ w.I, x ≠ []) (hn : ∀ x ∈ w.I, w.c x ≠ 0)
    (ha : AllWhole b (w.digit χ f)) :
    w.I = ∅ ∧ (Function.support f).Finite := by
  have hi := eliminate hb hc hf hw hn ha
  refine ⟨hi,?_⟩
  by_contra hin
  obtain ⟨a,ha',hm⟩ := hf.repeat_weight hin
  obtain ⟨z,hz⟩ := threshold (a:=a) hb
  have hd : w.degree 1 := by simp [degree,hi]
  obtain ⟨t,N,E,ht,he,hs⟩ := hd.uniform (by decide) hb hc hf ha z
  obtain ⟨P,hP,hc',hp⟩ := hf.multiply ha' hm N t
  have ht' := hs P hP (hc'.trans (Nat.mul_le_mul_right t (Nat.le_add_left ..)))
  simp only [pow_one,digit,poly,hi,sum_empty,zero_add,hp,hf.unit,sub_zero] at ht'
  simp only [pow_one] at he
  exact ht'.impossible (by have : (0:ℝ) < t := (by positivity); linarith) ht ha' hz

end PrimeWords
