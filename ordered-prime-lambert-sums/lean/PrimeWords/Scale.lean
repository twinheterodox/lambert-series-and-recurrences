module

public import PrimeWords.Credit
public import CoprimeSums.Bands

@[expose] public section
noncomputable section
namespace PrimeWords
open Finset


namespace Screen
open CoprimeSums.Sieve

def Z (h : ℕ) := 2^(4^h)
def reserve (s j : ℕ) := 1000*s*(j+1)
def credit (s j h : ℕ) := (Z h:ℝ)^reserve s j
def loss (j : ℕ) : ℝ := 12*(1/2)^(j+6)

def Fits (s j h : ℕ) (B : ℕ → Finset ℕ) (S : Finset ℕ) :=
  ∀ i ∈ S, 2 < i ∧ i ≤ Z h ∧ ∀ t, t < h → Z t < i → #(B i) ≤ s*(j+h-t)

theorem Z_two (h : ℕ) : 2 ≤ Z h :=
  Nat.le_self_pow (by positivity) _

theorem Z_step (h : ℕ) : Z (h+1) = Z h ^ 4 := by
  unfold Z
  rw [pow_succ (4:ℕ) h,pow_mul]

theorem rem_bounds (j : ℕ) : loss j ≤ 1/4 ∧ 0 ≤ loss j := by
  have hh := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (by omega : 6 ≤ j+6)
  unfold loss
  constructor
  · linarith
  · positivity

variable {S T : Finset ℕ} {B : ℕ → Finset ℕ} {s j h : ℕ}

theorem expense (H : Valid id B S) (ha : ∀ i ∈ S, 2 < i ∧ i ≤ Z h) :
    cost B S ≤ (Z h:ℝ)^3 := by
  have hs : #S ≤ Z h := by
    apply (card_le_card (show S ⊆ Icc 1 (Z h) from fun i hi =>
      mem_Icc.mpr ⟨le_trans (by decide : 1 ≤ 2) (ha i hi).1.le,(ha i hi).2⟩)).trans
    simp
  have hc (i) (hi : i ∈ S) : #(B i) ≤ Z h := by
    have hh : B i ⊆ range i := fun a ha => mem_range.mpr (H.res i hi a ha)
    exact (card_le_card hh).trans (by rw [card_range];exact (ha i hi).2)
  have hsum := sum_le_sum (s:=S) (f:=fun i => (#(B i):ℝ)) (g:=fun _ => (Z h:ℝ))
    fun i hi => by exact_mod_cast hc i hi
  rw [sum_const,nsmul_eq_mul] at hsum
  have hh := mul_le_mul_of_nonneg_right (show (#S:ℝ) ≤ Z h by exact_mod_cast hs)
    (by positivity : (0:ℝ) ≤ Z h)
  have hz : 2 ≤ (Z h:ℝ) := by exact_mod_cast Z_two h
  unfold cost
  nlinarith [mul_nonneg (show 0 ≤ (Z h:ℝ)-2 by linarith) (sq_nonneg (Z h:ℝ))]

theorem outer (H : Valid id B T) (hh : Fits s j (h+1) B T)
    (hi : ∀ i ∈ T, Z h < i) :
    ∑ i ∈ T, p id B i ≤ ((8*(s*(j+1)):ℕ):ℝ) := by
  have hv := CoprimeSums.reciprocal_bands 2 (Z h) (Z_two _) T
    (fun i hi k hk hne => H.cop i hi k hk hne) (fun i hm => ⟨hi i hm,by
      rw [show (2:ℕ)^2=4 by decide,← Z_step];exact (hh i hm).2.1⟩)
  have e (i) (hm : i ∈ T) : p id B i ≤ (s*(j+1):ℕ)*(1/(i:ℝ)) := by
    have hl := (hh i hm).2.2 _ (by omega : h < h+1) (hi i hm)
    rw [show j+(h+1)-h = j+1 by omega] at hl
    simp only [p,id_eq,← mul_div_assoc,mul_one]
    exact div_le_div_of_nonneg_right (by exact_mod_cast hl) (by positivity)
  apply (sum_le_sum e).trans
  rw [← mul_sum]
  apply (mul_le_mul_of_nonneg_left hv (by positivity : (0:ℝ) ≤ ↑(s*(j+1):ℕ))).trans
  push_cast
  exact le_of_eq (by ring)


theorem amount (hs : 1 ≤ s) (H : Valid id B T) (hh : Fits s j (h+1) B T) :
    let a := 8*(s*(j+1))
    3*credit s (j+1) h * (2^(4*a)*cost B T^(8*a+j+6)) ≤ credit s j (h+1) := by
  intro a
  let x := (Z h:ℝ)
  have hx : 2 ≤ x := by unfold x;exact_mod_cast Z_two _
  have hc := expense H (h:=h+1) fun i hi => ⟨(hh i hi).1,(hh i hi).2.1⟩
  have he : (Z (h+1):ℝ) = x^4 := by rw [Z_step,Nat.cast_pow]
  rw [he,← pow_mul] at hc
  have hw : 3 ≤ x^2 := by nlinarith
  have hn := cost_ge B T
  unfold credit
  rw [he,← pow_mul]
  change 3*x^reserve s (j+1)*(2^(4*a)*cost B T^(8*a+j+6)) ≤ x^(4*reserve s j)
  calc
    _ ≤ x^2*x^reserve s (j+1)*(x^(4*a)*(x^(4*3))^(8*a+j+6)) := by gcongr
    _ ≤ _ := by
      rw [← pow_mul,← pow_add,← pow_add,← pow_add]
      apply pow_le_pow_right₀ (by linarith : 1 ≤ x)
      unfold reserve a
      nlinarith

theorem budget (hs : 1 ≤ s) (H : Valid id B S) (f : Fits s j h B S) :
    Credit B S (loss j) (credit s j h) := by
  induction h generalizing j S with
  | zero =>
    have hs' : S = ∅ := eq_empty_of_forall_notMem fun i hi =>
      (f i hi).1.not_ge (f i hi).2.1
    rw [hs']
    exact (Credit.empty B).weaken (rem_bounds _).2
      (one_le_pow₀ (by norm_num [Z]))
  | succ h ih =>
    let L := S.filter (fun i => i ≤ Z h)
    let T := S.filter (fun i => Z h < i)
    have hl : L ⊆ S := filter_subset _ _
    have ht : T ⊆ S := filter_subset _ _
    have ht' : Fits s j (h+1) B T := fun i hi => f _ (ht hi)
    have hU : L ∪ T = S := by
      ext i
      simp only [L,T,mem_union,mem_filter,← and_or_left,le_or_gt i (Z h),and_true]
    have hd : Disjoint L T := disjoint_left.mpr fun i hi hi' =>
      (mem_filter.mp hi').2.not_ge (mem_filter.mp hi).2
    have cl := ih (j:=j+1) (H.mono hl) (fun i hi => by
      obtain ⟨hm,hu⟩ := mem_filter.mp hi
      refine ⟨(f _ hm).1,hu,fun t ht hw => ?_⟩
      have he := (f _ hm).2.2 t (by omega) hw
      rwa [show j+(h+1)-t=j+1+h-t by omega] at he)
    have hc := outer (H.mono ht) ht' (fun i hi => (mem_filter.mp hi).2)
    have ct := local_credit (j:=j) (H.mono ht) hc
    have cr := cl.join ct ((rem_bounds _).1.trans (by norm_num)) (hU.symm ▸ H) hd
    rw [hU] at cr
    refine cr.weaken ?_ (amount hs (H.mono ht) ht')
    unfold loss
    rw [show j+1+6=j+6+1 by omega,pow_succ]
    exact le_of_eq (by ring)

end Screen

end PrimeWords
