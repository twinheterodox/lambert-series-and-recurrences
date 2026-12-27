module
public import Patterns.Balance

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

namespace Layer
open E257 Sieve Pool Real
open scoped Classical

theorem length {P B : Finset ℕ} {z : ℝ} (hz : 0 < z) (h : avail z B P) :
    (P.card:ℝ)*log z ≤ mass P := by
  simpa [mass] using sum_le_sum (s:=P) (f:=fun _ => log z) (g:=fun p : ℕ => log p)
      (fun p hp => log_le_log hz (h p hp).2.1.le)

theorem unit_supply :
    ∀ᶠ z : ℝ in atTop, ∀ B : Finset ℕ, (B.card:ℝ) ≤ 2*z →
      ∀ W : ℕ, 0 < W → (W:ℝ) ≤ z → 2 ∣ W → Supply W B z := by
  have hlim : Tendsto (fun z : ℝ => 1200000 * log z) atTop atTop :=
    tendsto_log_atTop.const_mul_atTop (by norm_num)
  have hη := rate_ok (R:=1) (by norm_num)
  filter_upwards [hlim.eventually (room 1),
    hlim.eventually (small_cost hη.1 hη.2 1),eventually_ge_atTop (3:ℝ)]
      with z ht hc hz
  intro B hb W hw hw' h2 D hD u
  have : NeZero W := ⟨hw.ne'⟩
  let T := 1200000 * log z
  have ht' : 1 < T := ht.1
  have hz' : 0 < z := by linarith
  have hl := log_pos (by linarith : 1 < z)
  have h₁ : 2 * (W:ℝ) ≤ exp (T/50) := by
    calc
      _ ≤ z*z := by nlinarith
      _ = exp (log z + log z) := by rw [exp_add,exp_log hz']
      _ ≤ exp (T/50) := exp_le_exp.mpr (by unfold T; linarith)
  have h₂ : (W:ℝ) ≤ exp T :=
    (show (W:ℝ) ≤ 2*W by linarith).trans (h₁.trans (exp_le_exp.mpr (by linarith)))
  have hlen : exp (98*T/100) ≤ num T W := by
    have h1 : (0:ℝ) < W := by exact_mod_cast hw
    have he : 1 ≤ exp (98*T/100) := one_le_exp (by linarith)
    have h' := mul_le_mul_of_nonneg_right h₁ (exp_pos (98*T/100)).le
    rw [← exp_add,show T/50+98*T/100 = T by ring] at h'
    have h2' : exp T < ((num T W:ℝ)+1)*W := (div_lt_iff₀ h1).mp (Nat.lt_floor_add_one _)
    apply le_of_mul_le_mul_right _ h1
    linarith [mul_le_mul_of_nonneg_right he h1.le]
  let j := (u:ZMod W).val
  let a := start T W + j
  let A : Fin 1 → ℕ → ℕ := fun _ _ => a
  let S := sifted T 1 (num T W) W A
  have col : Column S T 1 (num T W) W A :=
    make_column ht' one_pos hw ht.2.1 hlen A
  have hbnd : Bounded S T a W := by
    intro x hx
    obtain ⟨hl',hu⟩ := progression hw T (mem_range.mp (col.sub hx))
    have hj : (j:ℝ) < W := Nat.cast_lt.mpr (ZMod.val_lt _)
    rw [show Sieve.val a W x = Sieve.val (start T W) W x + j by unfold a Sieve.val; omega,Nat.cast_add]
    exact ⟨Nat.add_pos_left (Nat.cast_pos.mp ((exp_pos T).trans hl')) _,by linarith⟩
  have hcop : Nat.Coprime a W := by
    unfold a start
    rw [add_comm,mul_comm W,Nat.coprime_add_mul_right_left]
    exact ZMod.val_coe_unit_coprime u
  have heq (x) : quotient a W x = Sieve.val a W x := by rw [quotient,hcop.gcd_eq_one,Nat.div_one]
  have hnr (x) (hx : x ∈ S) : rough (exp (rate 1*T)) (quotient a W x) := by
    rw [← rate_cut (R:=1) (t:=T) ht.2.2.1]
    refine col.rough_at ht' one_pos hw ht.2.2.1 ?_ 0 one_pos le_rfl hx ?_
    · intro p hp hle
      rwa [show p = 2 by have := hp.two_le; omega]
    change Nat.Coprime (quotient a W x) W
    rw [heq,Sieve.val,mul_comm W,Nat.coprime_add_mul_right_left]
    exact hcop
  have hsz : (↑(B ∪ D).card:ℝ) ≤ 2 * exp (rate 1*T/3) := by
    have hu := Nat.cast_le (α:=ℝ) |>.mpr (card_union_le B D)
    push_cast at hu
    rw [show rate 1*T/3 = log z + log z by norm_num [rate,T]; ring,exp_add,exp_log hz']
    nlinarith
  have hlarge : z ≤ exp (rate 1*T) := by
    rw [← log_le_iff_le_exp hz']
    norm_num [rate,T]
    linarith
  have hh := keep_half (B:=B ∪ D) col.classes (by positivity) hw
    (le_trans (by linarith : 1 ≤ z) hlarge) ({1} : Finset ℕ) (fun _ => a)
    (fun _ _ => hbnd) (fun _ _ => hnr) (by rw [card_singleton]; exact hc (B ∪ D) hsz)
  have hs : (0:ℝ) < S.card := Nat.cast_pos.mpr (card_pos.mpr col.classes.nonempty)
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.cast_pos.mp ((half_pos hs).trans_le hh))
  obtain ⟨hx,hgood⟩ := mem_filter.mp hx
  have hcl := hgood 1 (mem_singleton_self _)
  have hq := hnr x hx
  rw [heq] at hq
  change clean _ (quotient a W x) at hcl
  rw [heq] at hcl
  let n := Sieve.val a W x
  have hv : avail z (B ∪ D) n.primeFactors := by
    intro p hp
    obtain ⟨hp,hd,_⟩ := Nat.mem_primeFactors.mp hp
    exact ⟨hp,hlarge.trans_lt (hq p hp hd),hcl.2 p hp hd⟩
  have hm : mass n.primeFactors ≤ (cost:ℝ)*log z := by
    rw [hv.mass,Nat.prod_primeFactors_of_squarefree hcl.1]
    refine (log_le_log (Nat.cast_pos.mpr (hbnd x hx).1) (hbnd x hx).2).trans ?_
    rw [log_mul (by norm_num) (exp_pos T).ne',log_exp]
    norm_num [cost,T]
    linarith [log_le_log (by norm_num) hz]
  refine ⟨_,hv,Nat.cast_le (α:=ℝ) |>.mp
    (le_of_mul_le_mul_right ((length hz' hv).trans hm) hl),hm,?_⟩
  rw [Nat.prod_primeFactors_of_squarefree hcl.1]
  simp [Sieve.val,a,start,j]

end Layer

end Patterns
