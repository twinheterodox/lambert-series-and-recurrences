module
public import Patterns.Tail

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

namespace Switch
open Real E257 E257.Sieve
open E257.Pool hiding modulus
open scoped Classical
variable {b Q C k R D n : ℕ} {f u : ℕ → ℤ} {U : Finset ℕ}

theorem reduce {d a W x : ℕ} {η t : ℝ} {B : Finset ℕ}
    (ht : log 3 ≤ t) (ht' : 0 < t) (hη : 0 < η) (hw : 0 < W)
    (hd : d = val a W x) (h0 : 0 < quotient a W x)
    (h1 : (quotient a W x:ℝ) ≤ 3*exp t)
    (hr : rough (exp (η*t)) (quotient a W x)) (hc : clean B (quotient a W x))
    (hno : ¬∃ c e, Piece (Function.support f) B W ⌈2/η⌉₊ η t c e) :
    contribution f d = contribution f (Nat.gcd a W) := by
  have hg := Nat.gcd_pos_of_pos_right a hw
  have he := hd.trans (val_factor a W x)
  have hd' : 0 < d := he.symm ▸ Nat.mul_pos hg h0
  symm
  apply sum_subset
  · intro l hl
    have hld := Nat.dvd_of_mem_divisors hl
    exact Nat.mem_divisors.mpr ⟨hld.trans ⟨_,he⟩,hd'.ne'⟩
  intro l hl hno'
  by_contra hf
  exact hno (get_piece ht ht' hη hg (Nat.le_of_dvd hw (Nat.gcd_dvd_right a W))
    (show l ∈ Function.support f from hf)
    (fun h => hno' (Nat.mem_divisors.mpr ⟨h,hg.ne'⟩))
    (he ▸ Nat.dvd_of_mem_divisors hl) h0 h1 hr hc)

def Clear (b k R : ℕ) (u f : ℕ → ℤ) (W n : ℕ) :=
  ∃ m, 2*(b:ℤ)^k*|u (m+R)| < (b:ℤ)^R ∧
    ∀ j, 0 < j → j ≤ R → contribution f (m+j) = contribution f (Nat.gcd (n+j) W)

theorem read_row {d : ℕ} (hb : 2 ≤ b) (hf : ∀ m, |f m| ≤ C) (hu : Integral b f Q u)
    (hk : k ≤ R) (hR : 0 < R)
    (hp : priceFactor Q C b k * tailPrice b R < 1/2)
    (s : Space U D R d) (hn : Row U D n k d)
    (hs : ∀ p : ℕ, p.Prime → p ≤ 2*1*R → p ∣ modulus U D)
    (htail : ∀ j > R, (Nat.gcd (n+j) (modulus U D):ℝ) ≤ exp ((j:ℝ)/16)) :
    ∀ᶠ t : ℝ in atTop, ∀ B : Finset ℕ, (B.card:ℝ) ≤ 2*exp (rate R*t/3) →
    (¬∃ c e, Piece (Function.support f) B (modulus U D) ⌈2/rate R⌉₊ (rate R) t c e) →
      Clear b k R u f (modulus U D) n := by
  obtain ⟨hη,hη'⟩ := rate_ok hR
  let W := modulus U D
  have hw : 0 < W := s.good
  filter_upwards [room R,many hw,small_cost hη hη' R,eventually_ge_atTop (log 3),
    tendsto_exp_atTop.eventually (eventually_ge_atTop (n:ℝ))] with t ht hmany hcost hlog htn
  intro B hB hno
  obtain ⟨ht,hroom,hdepth,hlarge⟩ := ht
  let A : Fin 1 → ℕ → ℕ := fun _ j => n+j
  let S := sifted t 1 (num t W) W A
  have hc : Column S t 1 (num t W) W A := make_column ht (by decide) hw hroom hmany A
  have hm (x) (hx : x ∈ S) : (val n W x:ℝ) ≤ 2*exp t := by
    have h1 : (0:ℝ) < W := by exact_mod_cast hw
    have h3 : (num t W:ℝ)*W ≤ exp t := (le_div_iff₀ h1).mp (Nat.floor_le (by positivity))
    have h4 : (x:ℝ) ≤ num t W := Nat.cast_le.mpr (mem_range.mp (hc.sub hx)).le
    unfold Sieve.val
    push_cast
    linarith [mul_le_mul_of_nonneg_left h4 h1.le]
  have he (j x) : val (n+j) W x = val n W x + j := by unfold Sieve.val; omega
  have hbnd (j : ℕ) (hj : j ∈ Icc 1 R) : Bounded S t (n+j) W := by
    intro x hx
    obtain ⟨hj,hj'⟩ := mem_Icc.mp hj
    rw [he,Nat.cast_add]
    exact ⟨by omega,by linarith [hm x hx,show (j:ℝ) ≤ R from Nat.cast_le.mpr hj']⟩
  have hr (j : ℕ) (hj : j ∈ Icc 1 R) (x) (hx : x ∈ S) :
      rough (exp (rate R*t)) (quotient (n+j) W x) := by
    obtain ⟨hj,hj'⟩ := mem_Icc.mp hj
    rw [← rate_cut hdepth]
    apply hc.rough_at ht (by decide) hw hdepth hs 0 hj hj' hx
    change Nat.Coprime (quotient (n+j) W x) W
    have hg : Nat.gcd (val (n+j) W x) W = Nat.gcd (n+j) W := Nat.gcd_add_mul_left_left _ _ _
    have hsp := s.spare hn hk hj'
    change E257.CRT.Spare W (Nat.gcd (n+j) W) at hsp
    rw [← hg] at hsp
    rw [quotient,← hg]
    exact hsp.coprime hw
  have hkeep := keep_half (B:=B) hc.classes (exp_pos _).le hw (one_le_exp (show 0 ≤ rate R*t by
    have : 0 < t := zero_lt_one.trans ht
    positivity)) (Icc 1 R) (fun j => n+j) hbnd hr (by
      simpa only [Nat.card_Icc, Nat.add_sub_cancel] using hcost B hB)
  obtain ⟨x,hx,hsmall⟩ := select hb hf hu hp (val n W)
    (fun j hj => mean hc ht (by omega) (htail j hj) hm) hc.classes.nonempty (filter_subset _ _) hkeep
  obtain ⟨hx,hclean⟩ := mem_filter.mp hx
  refine ⟨val n W x,hsmall,?_⟩
  intro j hj hj'
  have hj0 := mem_Icc.mpr ⟨hj,hj'⟩
  have hq := (hbnd j hj0).quots x hx
  rw [sq_sqrt (by positivity)] at hq
  exact reduce hlog (zero_lt_one.trans ht) hη hw (he j x).symm hq.1 hq.2
    (hr j hj0 x hx) (hclean j hj0) hno

end Switch

end Patterns
