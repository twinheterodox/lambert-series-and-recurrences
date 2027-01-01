module
public import Multiplicity.Basic
public import Multiplicity.Read
public import LargeBases.Divisors

@[expose] public section
namespace Multiplicity
open Finset LargeBases E257.Sieve
noncomputable section
variable {b n p : ℕ} {f : ℕ → ℕ} {K x : ℝ}

def Light (K : ℝ) (p : ℕ) : Prop :=
  ∃ t : ℝ, HasSum (fun j : ℕ => tau (p+j+1)*(1/2:ℝ)^j) t ∧ t ≤ K

def Supply (K : ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∃ p, Nat.Prime p ∧ n < p ∧ p < 2*n ∧ Light K p

theorem read_light (hb : 2 ≤ b) (hf : ∀ i, f i ≤ b) (hl : Light K p) :
    0 ≤ tail f b p ∧ tail f b p ≤ K := by
  obtain ⟨t,ht,hk⟩ := hl
  have hs := tail_series hb hf p
  have bp : (0:ℝ) < b := by positivity
  rw [← hs.tsum_eq]
  refine ⟨tsum_nonneg (fun _ => by positivity), le_trans ?_ hk⟩
  rw [← ht.tsum_eq]
  apply Summable.tsum_le_tsum _ hs.summable ht.summable
  intro j
  have h : (F f (p+j+1):ℝ) ≤ tau (p+j+1)*b := by
    unfold tau
    exact_mod_cast F_le hf _
  have hi : 1/(b:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hb)
  calc
    _ ≤ tau (p+j+1)*b*(1/(b:ℝ))^(j+1) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = tau (p+j+1)*(1/(b:ℝ))^j := by rw [pow_succ]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hi j)
      (by unfold tau; positivity)

theorem tiny (hb : 2 ≤ b) (hn : 2 ≤ n) (hp : p+2 ≤ 2*n) :
    (b:ℝ)^p * (w b n - 1/(b:ℝ)^n) ≤ 1/2 := by
  have bp := one_lt hb
  have bb : (2:ℝ) ≤ b := by exact_mod_cast hb
  have h := denom hb (show n ≠ 0 by omega)
  have h₂ : (4:ℝ) ≤ (b:ℝ)^n := by
    calc
      _ = (2:ℝ)^2 := by norm_num
      _ ≤ (b:ℝ)^2 := by gcongr
      _ ≤ _ := pow_le_pow_right₀ bp.le hn
  have h₃ : (b:ℝ)^(p+2) ≤ (b:ℝ)^(2*n) := pow_le_pow_right₀ bp.le hp
  rw [pow_add,two_mul,pow_add] at h₃
  have h₄ : (b:ℝ)^p * 4 ≤ (b:ℝ)^n * (b:ℝ)^n :=
    (mul_le_mul_of_nonneg_left (by nlinarith : (4:ℝ) ≤ (b:ℝ)^2) (by positivity)).trans h₃
  unfold w
  field_simp
  nlinarith [show (0:ℝ) ≤ (b:ℝ)^p by positivity]

theorem obstruction (hb : 2 ≤ b) (hf : ∀ i, f i < b) (h1 : f 1 = 0)
    (hs : ∀ i, n < i → f i = 0) (hn : 2 ≤ n) (hk : 2*K < b)
    (supply : Supply K) (hi : ∃ a : ℤ, (a:ℝ) = (b:ℝ)^n*x)
    (hw : x - pref b f n ≤ w b n) : x - pref b f n ≤ 1/(b:ℝ)^n := by
  by_contra! hx
  obtain ⟨q,hq,hqn,hq2,hl⟩ := supply n hn
  obtain ⟨p,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne_zero
  have ht := read_light hb (fun i => (hf i).le) hl
  have hv : value f b = pref b f n := by
    have ha := after hb hf n
    rw [← sub_eq_zero,← ha.tsum_eq]
    simp [show ∀ j : ℕ, f (n+(j+1)) = 0 from fun j => hs _ (by omega)]
  have hz : F f (p+1) = 0 := by
    simp [F,hq.divisors,h1,hs _ hqn]
  have hs' := step hb (fun i => (hf i).le) p
  rw [hz,Nat.cast_zero,sub_eq_zero] at hs'
  have bp : (0:ℝ) < b := by positivity
  have ht0 : 0 ≤ tail f b p := nonneg_of_mul_nonneg_right (ht.1.trans_eq hs'.symm) bp
  have ht1 : tail f b p < 1/2 := by
    apply (mul_lt_mul_iff_of_pos_left bp).mp
    rw [hs']
    linarith [ht.2]
  obtain ⟨a,ha⟩ := hi
  obtain ⟨z,hz'⟩ := integral hb (fun i => (hf i).le) p
  rw [hv] at hz'
  let k : ℤ := (b:ℤ)^(p-n)*(a-1)-z
  have eq : (k:ℝ) = (b:ℝ)^p * (x - pref b f n - 1/(b:ℝ)^n) + tail f b p := by
    dsimp [k]
    push_cast
    rw [ha,hz',show (b:ℝ)^p = (b:ℝ)^(p-n)*(b:ℝ)^n by
      rw [← pow_add,Nat.sub_add_cancel (show n ≤ p by omega)]]
    field_simp
    ring
  have hpos : (0:ℝ) < k := by
    rw [eq]
    exact add_pos_of_pos_of_nonneg (mul_pos (by positivity) (sub_pos.mpr hx)) ht0
  have hlt : (k:ℝ) < 1 := by
    rw [eq]
    have hh := (mul_le_mul_of_nonneg_left (sub_le_sub hw (le_refl (1/(b:ℝ)^n)))
      (show 0 ≤ (b:ℝ)^p by positivity)).trans (tiny hb hn (by omega))
    linarith
  have hpos' : (0:ℤ) < k := by exact_mod_cast hpos
  have hlt' : k < (1:ℤ) := by exact_mod_cast hlt
  omega

end
end Multiplicity
