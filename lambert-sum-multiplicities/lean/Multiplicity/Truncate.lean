module
public import Multiplicity.Bank

@[expose] public section
namespace Multiplicity.Primes
open Finset E257.Sieve
noncomputable section

variable {F : Distribution} {q : ℕ} {w : Weight} {v E D A B : ℝ} {L : List ℕ} {R : Rules}

theorem Good.truncate (h : Good F q w v E D) (he : 0 ≤ E) (hd : 0 ≤ D)
    (ha : 1 ≤ A) (hb : 1 ≤ B) (hq : 0 < q)
    (hr : ∀ p ∈ L, Reduced F R p ∧ ((R p).card:ℝ) ≤ A ∧ (p:ℝ) ≤ B)
    (hp : ∀ p ∈ L, Nat.Prime p)
    (hu : L.Nodup) (hc : L.prod.Coprime q) (k : ℕ) :
    Good F (L.prod * q) (fun x => tr (fun p => hit R p x) k L * w x)
      (tr (prob R) k L * v) (A^k*E) (B^k*D) := by
  induction L generalizing k with
  | nil =>
    have h₁ := h.grow (le_mul_of_one_le_left he (one_le_pow₀ (n:=k) ha))
      (le_mul_of_one_le_left hd (one_le_pow₀ (n:=k) hb))
    simpa using h₁
  | cons p L ih =>
    simp only [List.forall_mem_cons] at hr hp
    rw [List.nodup_cons] at hu
    rw [List.prod_cons,Nat.coprime_mul_iff_left] at hc
    rw [List.prod_cons,mul_assoc]
    have hcp : p.Coprime (L.prod * q) := by
      refine Nat.Coprime.mul_right (Nat.coprime_list_prod_right_iff.mpr ?_) hc.1
      exact fun i hi => (Nat.coprime_primes hp.1 (hp.2 i hi)).mpr
        (fun heq => hu.1 (heq.symm ▸ hi))
    have hq' : 0 < L.prod*q := Nat.mul_pos (List.prod_pos (fun i hi => (hp.2 i hi).pos)) hq
    have hi := ih hr.2 hp.2 hu.2 hc.2
    intro m a hm hm' hx hy hs
    have hbank := bank_step (F:=F) (m:=m) hp.1 hq' hcp
    have hmain := hi k m a hm (Nat.coprime_mul_iff_right.mp hm').2 hx hy hs
    cases k with
    | zero =>
      simp only [tr,one_mul] at hmain ⊢
      exact hmain.trans (mul_le_mul_of_nonneg_left
        ((le_add_of_nonneg_right (bank_nn _ _ _)).trans hbank) (by simpa using he))
    | succ k =>
      have hb' : (↑(m*p):ℝ)*(B^k*D) ≤ F.Y := by
        refine le_trans ?_ hy
        rw [Nat.cast_mul,pow_succ',mul_assoc B,mul_assoc]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hr.1.2.2 (by positivity)) (Nat.cast_nonneg _)
      have ht := masked (hi k) hp.1 hcp hr.1.1 hm hm' hx hb' hs
      let f := fun x => tr (fun p => hit R p x) (k+1) L * w x
      let g := fun x => hit R p x * (tr (fun p => hit R p x) k L * w x)
      let u := tr (prob R) (k+1) L * v
      let z := prob R p * (tr (prob R) k L * v)
      let a₀ := (F.S.card:ℝ)/m.totient
      have heq : count F.S m a (fun x => f x - g x) =
          count F.S m a f - count F.S m a g := by
        unfold count
        rw [← sum_sub_distrib]
        exact sum_congr rfl (fun i _ => by split <;> simp_all only [sub_zero])
      simp only [tr,sub_mul,mul_assoc]
      change |count F.S m a (fun x => f x - g x) - a₀*(u-z)| ≤ _
      rw [heq,show count F.S m a f - count F.S m a g - a₀*(u-z) =
        (count F.S m a f-a₀*u) - (count F.S m a g-a₀*z) by ring]
      refine (abs_sub _ _).trans ((add_le_add hmain ht).trans ?_)
      rw [← mul_assoc (A^(k+1))]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hbank (show 0 ≤ A^(k+1)*E by positivity))
      rw [mul_add]
      exact add_le_add le_rfl (by
        rw [pow_succ',mul_assoc A,mul_assoc A]
        exact mul_le_mul_of_nonneg_right hr.1.2.1
          (mul_nonneg (by positivity) (bank_nn _ _ _)))

end
end Multiplicity.Primes
