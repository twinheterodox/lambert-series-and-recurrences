module
public import Patterns.Units

@[expose] public section

/- Adapted from C. M. Hong (26 December 2026), Erdős Problem 257,
   Growing Prime-Factor Bounds with a Small Radix. Lean certificate,
   https://doi.org/10.5281/zenodo.25645461 (CC BY 4.0).
   Ported from Lean 4.29 to 4.36 and regrouped by topic. -/

namespace E257.Sieve
open Finset Real Filter
noncomputable section
variable {ι : Type} [Fintype ι]
variable {T : ℝ} {N J n p a j W : ℕ} {S : Finset ℕ}

def blockers (a W p : ℕ) :=
  if p ∣ W / Nat.gcd a W then ∅ else roots (a / Nat.gcd a W) (W / Nat.gcd a W) p

theorem blocks_one (hp : Nat.Prime p) (a W : ℕ) : (blockers a W p).card ≤ 1 := by
  unfold blockers
  split
  · simp
  next h => exact roots_one hp h _

theorem blocks_hit {x : ℕ} (hw : 0 < W) (hp : Nat.Prime p) (hd : p ∣ quotient a W x) :
    x%p ∈ blockers a W p := by
  rw [blockers,ite_eq_right (hp.coprime_iff_not_dvd.mp
    ((quotient_coprime hw a x).of_dvd_left hd))]
  rw [quotient_eq hw] at hd
  exact hit_root hd hp.pos

def mixedRules (T : ℝ) (N J : ℕ) (w : ι → ℕ) (A : ι → ℕ → ℕ) : Rules :=
  fun p => (active T N J 1 p).biUnion fun j =>
    univ.biUnion fun i => blockers (A i j) (w i) p

variable {w : ι → ℕ} {A : ι → ℕ → ℕ}

theorem mixed_admissible (ht : 0 < T) (hn : 0 < N) (hj : 0 < J)
    (hnum : Fintype.card ι = N) (w : ι → ℕ) (A : ι → ℕ → ℕ) : Admiss T N J (mixedRules T N J w A) := by
  intro k _ _ p hp
  let D := active T N J 1 p
  obtain ⟨hc,hhalf⟩ := active_size ht hn hj hp 1
  have hcard : (mixedRules T N J w A p).card ≤ N*D.card := by
    refine card_biUnion_le.trans ?_
    have he : (∑ _j ∈ D, N) = N*D.card := by simp [mul_comm]
    rw [← he]
    refine sum_le_sum fun j _ => card_biUnion_le.trans ?_
    exact (sum_le_sum (s:=univ) (fun i _ => blocks_one (mem_pool.mp hp).1 (A i j) (w i))).trans
      (by simp [hnum])
  refine ⟨?_,(Nat.mul_le_mul_right 2 hcard).trans ?_,hcard.trans (Nat.mul_le_mul_left N hc)⟩
  · intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    obtain ⟨r,_,hr⟩ := mem_biUnion.mp hi
    unfold blockers at hr
    split at hr
    · simp at hr
    exact (mem_filter.mp hr).1
  · rw [mul_comm,← mul_assoc]
    exact hhalf


structure Many (S : Finset ℕ) (T : ℝ) (N n : ℕ) (w : ι → ℕ) (A : ι → ℕ → ℕ) : Prop where
  sub : S ⊆ range n
  classes : Residues S (exp (-3*T/4))
  pos : ∀ i, 0 < w i
  avoids : ∀ i, ∀ j, 0 < j → j ≤ depth T →
    ∀ x ∈ S, ∀ p : ℕ, p.Prime → p ∣ quotient (A i j) (w i) x →
      2*N*j < p → (p:ℝ) ≤ Z T N (depth T) j → False

theorem make_many (ht : 1 < T) (hn : 0 < N) (he : Fintype.card ι = N)
    (hw : ∀ i, 0 < w i) (hroom : Room T N (depth T))
    (hlen : exp (98*T/100) ≤ n) (A : ι → ℕ → ℕ) :
    ∃ S, Many S T N n w A := by
  have H := (residue_sieve
    (mixed_admissible (zero_lt_one.trans ht) hn (depth_pos ht) he w A)
    hn (depth_pos ht) hroom hlen).2
  refine ⟨_,filter_subset _ _,H,hw,?_⟩
  intro i j hj hj' x hx p hp hd hl hu
  have hz := Z_anti (zero_lt_one.trans ht) hn (depth_pos ht) (show 0 < 1 by decide) hj
  have hm := covered ht hn hp (hu.trans hz)
  refine (mem_filter.mp hx).2 p hm ?_
  exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_Icc.mpr ⟨hj,hj'⟩,hl,hu,hp.not_dvd_one⟩,
    mem_biUnion.mpr ⟨i,mem_univ _,blocks_hit (hw i) hp hd⟩⟩

omit [Fintype ι] in
theorem Many.short (h : Many S T N n w A) (ht : 1 < T) (hn : 0 < N)
    (i : ι) (hj : 0 < j) (hj' : j ≤ depth T) (hb : Bounded S T (A i j) (w i)) :
    ∑ x ∈ S, tau (quotient (A i j) (w i) x) ≤ meanBound N j * S.card := by
  have hm := sharp_mean ht.le (h.pos i) hn hj hj' h.classes hb (g:=1) one_pos
    (fun x hx p hp hd hl hu => (h.avoids i j hj hj' x hx p hp hd hl hu).elim)
  simpa [tau] using hm

open Classical in
theorem keep_mixed {κ : Type*} {err z : ℝ} {B : Finset ℕ} (hs : Residues S err) (he : 0 ≤ err)
    (v : κ → ℕ) (hw : ∀ i, 0 < v i) (hz : 1 ≤ z) (I : Finset κ) (f : κ → ℕ)
    (hb : ∀ i ∈ I, Bounded S T (f i) (v i))
    (hr : ∀ i ∈ I, ∀ x ∈ S, rough z (quotient (f i) (v i) x))
    (hcost : I.card * badCost B z (√(3*exp T)) err ≤ 1/2) :
    (S.card:ℝ)/2 ≤ ((S.filter fun x => ∀ i ∈ I, clean B (quotient (f i) (v i) x)).card:ℝ) := by
  let g (i : κ) := S.filter fun x => ¬clean B (quotient (f i) (v i) x)
  have hf (i) (hi : i ∈ I) : ((g i).card:ℝ) ≤ badCost B z (√(3*exp T)) err * S.card :=
    bad_count hs he (hw i) (hb i hi).quots (by positivity) hz (hr i hi) B
  have h := sum_event g (fun _ => badCost B z (√(3*exp T)) err) hf
  rw [sum_const,nsmul_eq_mul] at h
  have h' := h.trans (mul_le_mul_of_nonneg_right hcost (Nat.cast_nonneg S.card))
  let G := S.filter fun x => ∀ i ∈ I, clean B (quotient (f i) (v i) x)
  have hsub : S ⊆ G ∪ I.biUnion g := by
    intro x hx
    by_cases hgood : ∀ i ∈ I, clean B (quotient (f i) (v i) x)
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,hgood⟩)
    push Not at hgood
    obtain ⟨i,hi,hbad⟩ := hgood
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hx,hbad⟩⟩)
  have hsum : (S.card:ℝ) ≤ G.card + (I.biUnion g).card := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  change _ ≤ (G.card:ℝ)
  linarith


end
end E257.Sieve
