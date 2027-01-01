module

public import Mathlib.Combinatorics.Pigeonhole
public import LargeBases.Sifting

@[expose] public section

/- Adapted from C. M. Hong (26 December 2026), Erdős Problem 257,
   Growing Prime-Factor Bounds with a Small Radix. Lean certificate,
   https://doi.org/10.5281/zenodo.25645461 (CC BY 4.0).
   Ported from Lean 4.29 to 4.36 and regrouped by topic. -/

/- BadEvents257 -/
namespace E257.Sieve
open Finset Real
noncomputable section
open scoped Classical

def clean (B : Finset ℕ) (d : ℕ) : Prop :=
  Squarefree d ∧ ∀ p : ℕ, p.Prime → p ∣ d → p ∉ B

def rough (z : ℝ) (d : ℕ) : Prop := ∀ p : ℕ, p.Prime → p ∣ d → z < p

variable {S B : Finset ℕ} {a W N j : ℕ} {err Y T z : ℝ}

theorem sum_event {ι : Type*} {I : Finset ι} (f : ι → Finset ℕ) (w : ι → ℝ)
    (h : ∀ i ∈ I, ((f i).card:ℝ) ≤ w i * S.card) :
    ((I.biUnion f).card : ℝ) ≤ (∑ i ∈ I, w i) * S.card := by
  rw [sum_mul]
  refine le_trans ?_ (sum_le_sum h)
  exact_mod_cast (card_biUnion_le (s:=I) (t:=f))

theorem square_sum (t M : ℕ) (ht : 0 < t) :
    ∑ i ∈ Ico t (t+M), (8:ℝ) / ((i:ℝ)+1)^2 ≤ (8:ℝ)/t := by
  let g (i : ℕ) : ℝ := -(8/(i:ℝ))
  have he := sum_Ico_sub g (Nat.le_add_right t M)
  refine le_trans (b:=∑ i ∈ Ico t (t+M), (g (i+1)-g i)) ?_ ?_
  · refine sum_le_sum fun i hi => ?_
    have hp : (0:ℝ) < i := by exact_mod_cast ht.trans_le (mem_Ico.mp hi).1
    unfold g
    push_cast
    field_simp
    linarith
  · rw [he]
    unfold g
    linarith [show 0 ≤ 8 / (↑(t+M):ℝ) by positivity]

theorem nonsquare (h : Residues S err) (he : 0 ≤ err) (hw : 0 < W)
    (hs : ∀ x ∈ S, 0 < quotient a W x ∧ (quotient a W x:ℝ) ≤ Y^2)
    (hy : 0 ≤ Y) (hz : 1 ≤ z) (hr : ∀ x ∈ S, rough z (quotient a W x)) :
    ((S.filter fun x => ¬ Squarefree (quotient a W x)).card:ℝ) ≤
      (16/z + Y*err)*S.card := by
  let t := ⌊z⌋₊
  let M := ⌊Y⌋₊
  have ht : 0 < t := Nat.floor_pos.mpr hz
  let I := Ico t (t+M)
  let f := fun i : ℕ => S.filter fun x => Nat.Prime (i+1) ∧ (i+1)^2 ∣ quotient a W x
  have hsub : (S.filter fun x => ¬ Squarefree (quotient a W x)) ⊆ I.biUnion f := by
    intro x hx
    obtain ⟨hx',hb⟩ := mem_filter.mp hx
    rw [Nat.squarefree_iff_prime_squarefree] at hb
    push Not at hb
    obtain ⟨p,hp,hp2⟩ := hb
    have hp' := hp
    have hp1 := hr x hx' p hp' ((dvd_mul_right _ _).trans hp2)
    have hp3 : t < p := by exact_mod_cast (Nat.floor_le (zero_le_one.trans hz)).trans_lt hp1
    have hp4 : p ≤ M := by
      have hlt : (p:ℝ)^2 ≤ Y^2 := le_trans (by
        rw [sq];exact_mod_cast Nat.le_of_dvd (hs x hx').1 hp2) (hs x hx').2
      exact Nat.le_floor (by nlinarith)
    apply mem_biUnion.mpr
    refine ⟨p-1,mem_Ico.mpr ⟨by omega,by omega⟩,mem_filter.mpr ⟨hx',?_⟩⟩
    rw [Nat.sub_add_cancel hp'.pos,sq]; exact ⟨hp',hp2⟩
  let w (i : ℕ) := 8/((i:ℝ)+1)^2+err
  have hf : ∀ i ∈ I, ((f i).card:ℝ) ≤ w i * S.card := by
    intro i _
    by_cases hp : Nat.Prime (i+1)
    · have hv := h.dvd he hw a (m:=(i+1)^2) (by positivity)
      unfold w f
      simpa [hp,Nat.primeFactors_prime_pow (show (2:ℕ) ≠ 0 by decide) hp,
        show (4:ℝ)*2=8 by norm_num] using hv
    · simp [f,hp]
      unfold w; positivity
  refine (Nat.cast_le.mpr (card_le_card hsub)).trans ((sum_event f w hf).trans ?_)
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  have h1 : z ≤ 2*(t:ℝ) := by
    have h2 : (1:ℝ) ≤ t := by exact_mod_cast ht
    have h3 : z < (t:ℝ)+1 := Nat.lt_floor_add_one z
    linarith
  have h2 : (8:ℝ)/t ≤ 16/z := by
    rw [div_le_div_iff₀ (by positivity) (zero_lt_one.trans_le hz)]
    linarith
  unfold w I
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.card_Ico,Nat.add_sub_cancel_left]
  exact add_le_add ((square_sum t M ht).trans h2) (mul_le_mul_of_nonneg_right (Nat.floor_le hy) he)

theorem banned_event (h : Residues S err) (he : 0 ≤ err) (hw : 0 < W)
    (hz : 0 < z) (hr : ∀ x ∈ S, rough z (quotient a W x)) (B : Finset ℕ) :
    ((S.filter fun x => ∃ p ∈ B, Nat.Prime p ∧ p ∣ quotient a W x).card:ℝ)
      ≤ (B.card * (8/z+err))*S.card := by
  let f (p : ℕ) := S.filter fun x => p.Prime ∧ p ∣ quotient a W x
  have hsub : (S.filter fun x => ∃ p ∈ B, Nat.Prime p ∧ p ∣ quotient a W x) ⊆ B.biUnion f := by
    intro x hx
    obtain ⟨hx',p,hp,h1,h2⟩ := mem_filter.mp hx
    exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hx',h1,h2⟩⟩
  have hf : ∀ p ∈ B, ((f p).card:ℝ) ≤ (8/z+err) * S.card := by
    intro p _
    by_cases hn : (f p).Nonempty
    · obtain ⟨x,hx⟩ := hn
      obtain ⟨hx',hp,hp'⟩ := mem_filter.mp hx
      have hz' := hr x hx' p hp hp'
      have hv := h.dvd he hw a hp.pos
      rw [hp.primeFactors,card_singleton,pow_one,show (4:ℝ)*2=8 by norm_num] at hv
      simp only [f,hp,true_and]
      exact hv.trans (mul_le_mul_of_nonneg_right (add_le_add_left
        (div_le_div_of_nonneg_left (by norm_num) hz hz'.le) _) (by positivity))
    · rw [not_nonempty_iff_eq_empty.mp hn,card_empty,Nat.cast_zero]
      positivity
  refine (Nat.cast_le.mpr (card_le_card hsub)).trans ?_
  simpa only [sum_const,nsmul_eq_mul] using sum_event (I:=B) f (fun _ => 8/z+err) hf

def badCost (B : Finset ℕ) (z Y err : ℝ) := 16/z + Y*err + B.card*(8/z+err)

theorem bad_count (h : Residues S err) (he : 0 ≤ err) (hw : 0 < W)
    (hs : ∀ x ∈ S, 0 < quotient a W x ∧ (quotient a W x:ℝ) ≤ Y^2)
    (hy : 0 ≤ Y) (hz : 1 ≤ z) (hr : ∀ x ∈ S, rough z (quotient a W x)) (B : Finset ℕ) :
    ((S.filter fun x => ¬ clean B (quotient a W x)).card:ℝ) ≤ badCost B z Y err * S.card := by
  have hn := nonsquare h he hw hs hy hz hr
  have hb := banned_event h he hw (zero_lt_one.trans_le hz) hr B
  unfold badCost
  rw [add_mul]
  refine le_trans ?_ (add_le_add hn hb)
  rw [← Nat.cast_add,Nat.cast_le]
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro x hx
  obtain ⟨hx',hbad⟩ := mem_filter.mp hx
  by_cases hq : Squarefree (quotient a W x)
  · apply mem_union_right
    refine mem_filter.mpr ⟨hx',?_⟩
    by_contra hnone
    exact hbad ⟨hq,fun p hp hd hpb => hnone ⟨p,hpb,hp,hd⟩⟩
  · exact mem_union_left _ (mem_filter.mpr ⟨hx',hq⟩)
end
end E257.Sieve

/- GoodOffsets257 -/
namespace E257.Sieve
open Finset Real
noncomputable section
open scoped Classical
variable {S B : Finset ℕ} {a W N n j R : ℕ} {T z err : ℝ} {A : Fin N → ℕ → ℕ}

theorem Column.rough_at (hc : Column S T N n W A) (ht : 1 < T)
    (hn : 0 < N) (hw : 0 < W) (hr : R ≤ depth T)
    (hs : ∀ p : ℕ, p.Prime → p ≤ 2*N*R → p ∣ W)
    (i : Fin N) (hj : 0 < j) (hj' : j ≤ R) {x : ℕ} (hx : x ∈ S)
    (hq : Nat.Coprime (quotient (A i j) W x) W) :
    rough (Z T N (depth T) R) (quotient (A i j) W x) := by
  intro p hp hd
  have hpW := hp.coprime_iff_not_dvd.mp (hq.of_dvd_left hd)
  have hl : 2*N*j < p := lt_of_not_ge fun h => hpW
    (hs p hp (h.trans (Nat.mul_le_mul_left _ hj')))
  by_contra! hf
  have hle := hf.trans (Z_anti (zero_lt_one.trans ht) hn (depth_pos ht) hj hj')
  exact hpW (((hc.excludes i j hj (hj'.trans hr)).allow hw hx hp hd hl hle).trans
    (Nat.gcd_dvd_right _ _))

theorem keep_half {ι : Type*} (hs : Residues S err) (he : 0 ≤ err)
    (hw : 0 < W) (hz : 1 ≤ z) (I : Finset ι) (f : ι → ℕ)
    (hb : ∀ i ∈ I, Bounded S T (f i) W)
    (hr : ∀ i ∈ I, ∀ x ∈ S, rough z (quotient (f i) W x))
    (hcost : I.card * badCost B z (√(3*exp T)) err ≤ 1/2) :
    (S.card:ℝ)/2 ≤ ((S.filter fun x => ∀ i ∈ I, clean B (quotient (f i) W x)).card:ℝ) := by
  let g (i : ι) := S.filter fun x => ¬clean B (quotient (f i) W x)
  have hf (i) (hi : i ∈ I) : ((g i).card:ℝ) ≤ badCost B z (√(3*exp T)) err * S.card :=
    bad_count hs he hw (hb i hi).quots (by positivity) hz (hr i hi) B
  have h := sum_event g (fun _ => badCost B z (√(3*exp T)) err) hf
  rw [sum_const,nsmul_eq_mul] at h
  have h' := h.trans (mul_le_mul_of_nonneg_right hcost (Nat.cast_nonneg S.card))
  let G := S.filter fun x => ∀ i ∈ I, clean B (quotient (f i) W x)
  have hsub : S ⊆ G ∪ I.biUnion g := by
    intro x hx
    by_cases hgood : ∀ i ∈ I, clean B (quotient (f i) W x)
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,hgood⟩)
    push Not at hgood
    obtain ⟨i,hi,hbad⟩ := hgood
    exact mem_union_right _ (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hx,hbad⟩⟩)
  have hsum : (S.card:ℝ) ≤ G.card + (I.biUnion g).card := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  change _ ≤ (G.card:ℝ)
  linarith

theorem rough_length {q : ℕ} (hq : q ≠ 0) (hr : rough (exp z) q) :
    q.primeFactorsList.length * z ≤ log (q : ℝ) := by
  apply (Real.exp_le_exp).mp
  rw [exp_log (by positivity), exp_nat_mul]
  have h : ∀ (l : List ℕ), (∀ p ∈ l, exp z ≤ p) → exp z ^ l.length ≤ (l.prod:ℝ) := by
    intro l
    induction l with
    | nil => simp
    | cons p l ih =>
      intro hp
      rw [List.length_cons,List.prod_cons,Nat.cast_mul,pow_succ']
      exact mul_le_mul (hp p (by simp)) (ih fun r hr' => hp r (by simp [hr'])) (by positivity)
        (by positivity)
  simpa only [Nat.prod_primeFactorsList hq] using h q.primeFactorsList
    (fun p hp => (hr p (Nat.prime_of_mem_primeFactorsList hp)
      (Nat.dvd_of_mem_primeFactorsList hp)).le)
end
end E257.Sieve
/- MeanF257 -/
namespace E257.Sieve
open Finset Real
open scoped Classical
noncomputable section
theorem tau_mul (a b : ℕ) : tau (a*b) ≤ tau a * tau b := by
  have hs : (a*b).divisors ⊆ (a.divisors ×ˢ b.divisors).image (fun p => p.1*p.2) := by
    intro k hk
    obtain ⟨hd,hne⟩ := Nat.mem_divisors.mp hk
    obtain ⟨u,v,hu,hv,he⟩ := Nat.dvd_mul.mp hd
    exact mem_image.mpr ⟨(u,v),mem_product.mpr ⟨Nat.mem_divisors.mpr
      ⟨hu,left_ne_zero_of_mul hne⟩,Nat.mem_divisors.mpr ⟨hv,right_ne_zero_of_mul hne⟩⟩,he⟩
  have hh := (card_le_card hs).trans card_image_le
  rw [card_product] at hh
  unfold tau
  exact_mod_cast hh

end
end E257.Sieve
/- Omega257 -/
namespace E257
open Finset
open scoped Classical
noncomputable section
def Ω (n : ℕ) := n.primeFactorsList.length

theorem Ω_mul {a b : ℕ} (ha : 0 < a) (hb : 0 < b) : Ω (a*b) = Ω a + Ω b := by
  simpa only [Ω,List.length_append] using (Nat.perm_primeFactorsList_mul ha.ne' hb.ne').length_eq

theorem Ω_mono {a b : ℕ} (h : a ∣ b) (hb : 0 < b) : Ω a ≤ Ω b :=
  (Nat.primeFactorsList_sublist_of_dvd h hb.ne').length_le

@[simp] theorem Ω_one : Ω 1 = 0 := by simp [Ω]

theorem Ω_prod {ι : Type*} (s : Finset ι) {f : ι → ℕ} (hp : ∀ i, 0 < f i) :
    Ω (∏ i ∈ s, f i) = ∑ i ∈ s, Ω (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [prod_insert hi,sum_insert hi,Ω_mul (hp i) (prod_pos fun j _ => hp j),ih]

theorem Ω_square {n : ℕ} (hn : 0 < n) : Ω (n^2) = 2 * Ω n := by
  rw [sq,Ω_mul hn hn,two_mul]

theorem pow_Ω {n : ℕ} (hn : 0 < n) : 2^Ω n ≤ n := by
  have h : ∀ l : List ℕ, (∀ p ∈ l, Nat.Prime p) → 2^l.length ≤ l.prod := by
    intro l
    induction l with
    | nil => simp
    | cons p l ih =>
      intro hp
      rw [List.length_cons,List.prod_cons,pow_succ']
      exact Nat.mul_le_mul (hp p (by simp)).two_le (ih fun q hq => hp q (by simp [hq]))
  simpa only [Ω,Nat.prod_primeFactorsList hn.ne'] using h n.primeFactorsList
    (fun _ hp => Nat.prime_of_mem_primeFactorsList hp)

theorem tau_pow {n : ℕ} (hn : 0 < n) : Sieve.tau n ≤ (2:ℝ)^Ω n := by
  have hl (l : List ℕ) (hp : ∀ p ∈ l, Nat.Prime p) : Sieve.tau l.prod ≤ (2:ℝ)^l.length := by
    induction l with
    | nil => simp [Sieve.tau]
    | cons p l ih =>
      have h1 : Sieve.tau p = 2 := by
        have h2 := hp p (by simp)
        simp [Sieve.tau,h2.divisors,h2.ne_one.symm]
      rw [List.length_cons,pow_succ',List.prod_cons]
      apply (Sieve.tau_mul _ _).trans
      rw [h1]
      exact mul_le_mul_of_nonneg_left (ih fun q hq => hp q (by simp [hq])) (by norm_num)
  simpa only [Ω,Nat.prod_primeFactorsList hn.ne'] using hl n.primeFactorsList
    (fun _ hp => Nat.prime_of_mem_primeFactorsList hp)

end
end E257
