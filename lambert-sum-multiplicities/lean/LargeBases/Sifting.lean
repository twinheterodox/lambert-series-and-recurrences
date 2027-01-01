module

public import Mathlib.Data.Int.CardIntervalMod
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Choose
public import Mathlib.Analysis.SpecificLimits.Fibonacci
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.LinearAlgebra.Matrix.SchurComplement
public import Mathlib.LinearAlgebra.Matrix.Gershgorin
public import Mathlib.Data.Nat.ChineseRemainder
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.NumberTheory.Divisors
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section

/- Adapted from C. M. Hong (26 December 2026), Erdős Problem 257,
   Growing Prime-Factor Bounds with a Small Radix. Lean certificate,
   https://doi.org/10.5281/zenodo.25645461 (CC BY 4.0).
   Ported from Lean 4.29 to 4.36 and regrouped by topic. -/

/- BandModel257 -/
namespace E257.Sieve
open Real
noncomputable section

/-- Truncated inclusion-exclusion, defined by singling out the first modulus. -/
def tr (f : ℕ → ℝ) : ℕ → List ℕ → ℝ
  | 0, _ => 1
  | _+1, [] => 1
  | k+1, p::L => tr f (k+1) L - f p * tr f k L

def avoid (f : ℕ → ℝ) (L : List ℕ) := (L.map fun p => 1 - f p).prod
def load (f : ℕ → ℝ) (L : List ℕ) := (L.map f).sum

variable {f : ℕ → ℝ} {L : List ℕ}

@[simp] theorem avoid_nil : avoid f [] = 1 := rfl
@[simp] theorem avoid_cons (p : ℕ) :
    avoid f (p::L) = (1-f p)*avoid f L := by simp [avoid]
@[simp] theorem tr_nil (k : ℕ) : tr f k [] = 1 := by cases k <;> rfl
@[simp] theorem load_nil : load f [] = 0 := rfl
@[simp] theorem load_cons (p : ℕ) : load f (p::L) = f p + load f L := by simp [load]

theorem avoid_mem (h : ∀ p ∈ L, 0 ≤ f p ∧ f p ≤ 1) :
    0 ≤ avoid f L ∧ avoid f L ≤ 1 := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.forall_mem_cons] at h
    rw [avoid_cons]
    obtain ⟨ha,hb⟩ := ih h.2
    exact ⟨mul_nonneg (by linarith [h.1]) ha, (mul_le_of_le_one_left ha (by linarith [h.1])).trans hb⟩

theorem bracket (h : ∀ p ∈ L, 0 ≤ f p ∧ f p ≤ 1) (k : ℕ) :
    tr f (2*k+1) L ≤ avoid f L ∧ avoid f L ≤ tr f (2*k) L := by
  induction L generalizing k with
  | nil => simp
  | cons p L ih =>
    have old := h
    simp only [List.forall_mem_cons] at h
    have hh := ih h.2 k
    constructor
    · rw [tr,avoid_cons,sub_mul,one_mul]
      exact sub_le_sub hh.1 (mul_le_mul_of_nonneg_left hh.2 h.1.1)
    · cases k with
      | zero => exact (avoid_mem old).2
      | succ k =>
        rw [show 2*(k+1) = (2*k+1)+1 by omega,tr,avoid_cons,sub_mul,one_mul]
        rw [show 2*(k+1) = (2*k+1)+1 by omega] at hh
        exact sub_le_sub hh.2 (mul_le_mul_of_nonneg_left (ih h.2 k).1 h.1.1)

theorem lower_prod (h : ∀ p ∈ L, 0 ≤ f p ∧ f p ≤ 1/2) :
    exp (-2*load f L) ≤ avoid f L := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.forall_mem_cons] at h
    rw [load_cons,mul_add,Real.exp_add,avoid_cons]
    refine mul_le_mul ?_ (ih h.2) (exp_pos _).le (by linarith [h.1])
    rw [neg_mul,Real.exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    have hm := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2*f p))
      (show 0 ≤ 1-f p by linarith [h.1])
    nlinarith [h.1.1,h.1.2]

/-- For arbitrary real probabilities. A generating function evaluated at 2
    replaces a factorial estimate of the neglected terms. -/
theorem tr_error (h : ∀ p ∈ L, 0 ≤ f p ∧ f p ≤ 1) (k : ℕ) :
    |tr f k L - avoid f L| * 2^k ≤ exp (2*load f L) := by
  induction L generalizing k with
  | nil => simp
  | cons p L ih =>
    have old := h
    simp only [List.forall_mem_cons] at h
    cases k with
    | zero =>
      rw [tr,pow_zero,mul_one,abs_of_nonneg (sub_nonneg.mpr (avoid_mem old).2)]
      have hpos : 0 ≤ load f (p::L) := List.sum_nonneg (by
        intro x hx
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
        exact (old i hi).1)
      linarith [add_one_le_exp (2*load f (p::L)),(avoid_mem old).1]
    | succ k =>
      rw [tr,avoid_cons,show tr f (k+1) L - f p * tr f k L - (1-f p)*avoid f L =
            (tr f (k+1) L-avoid f L) - f p*(tr f k L-avoid f L) by ring,
          load_cons,mul_add,Real.exp_add]
      refine (mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity)).trans ?_
      rw [abs_mul,abs_of_nonneg h.1.1,add_mul]
      have he := mul_le_mul_of_nonneg_left (ih h.2 k) (show 0 ≤ 2*f p by linarith [h.1])
      have hh := mul_le_mul_of_nonneg_right (add_one_le_exp (2*f p)) (exp_pos (2*load f L)).le
      have h1 := ih h.2 (k+1)
      rw [pow_succ] at h1 ⊢
      linarith

theorem exp_half_le_two : Real.exp (1/2) ≤ 2 := by
  have h := Real.add_one_le_exp (-(1/2))
  rw [Real.exp_neg] at h
  have hh := mul_le_mul_of_nonneg_right h (exp_pos (1/2)).le
  rw [inv_mul_cancel₀ (exp_pos _).ne'] at hh
  linarith

theorem tr_relative {r k : ℕ} (h : ∀ p ∈ L, 0 ≤ f p ∧ f p ≤ 1/2)
    (hc : 4*load f L ≤ (k:ℝ)/2-r/2) :
    |tr f k L - avoid f L| * 2^r ≤ avoid f L := by
  have ht := tr_error (f:=f) (L:=L) (fun p hp => ⟨(h p hp).1,by linarith [(h p hp).2]⟩) k
  have hr : r ≤ k := by
    have h0 : 0 ≤ load f L := List.sum_nonneg (by
      intro x hx
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
      exact (h i hi).1)
    exact_mod_cast (show (r:ℝ) ≤ k by linarith)
  have hpow : exp (4*load f L) ≤ 2^(k-r) := by
    refine le_trans (b:=exp ((↑(k-r):ℝ)*(1/2))) (Real.exp_le_exp.mpr ?_) ?_
    · rw [Nat.cast_sub hr]; linarith
    · rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (exp_pos _).le exp_half_le_two _
  apply le_trans _ (lower_prod h)
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < 2^(k-r) by positivity)
  rw [mul_assoc,← pow_add,Nat.add_sub_of_le hr]
  refine ht.trans ?_
  calc
    _ = exp (-2*load f L) * exp (4*load f L) := by rw [← Real.exp_add]; congr 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (exp_pos _).le
end
end E257.Sieve

/- BandCRT257 -/
/- Finite residue counts. All intervals have been translated to [0,n).
   The argument works for any positive, pairwise coprime moduli. -/
namespace E257.Sieve
open Finset
noncomputable section
abbrev Rules := ℕ → Finset ℕ
abbrev Weight := ℕ → ℝ

def stat (n m a : ℕ) (w : Weight) :=
  ∑ x ∈ range n, if x ≡ a [MOD m] then w x else 0

def Approx (n q : ℕ) (w : Weight) (v E : ℝ) : Prop :=
  ∀ m a : ℕ, 0 < m → Nat.Coprime m q →
    |stat n m a w - (n:ℝ) / m * v| ≤ E

def hit (R : Rules) (p x : ℕ) : ℝ := if x % p ∈ R p then 1 else 0
def frac (R : Rules) (p : ℕ) : ℝ := ((R p).card : ℝ) / p

variable {n q p : ℕ} {w w' : Weight} {v v' E E' : ℝ}

theorem flat (n q : ℕ) : Approx n q (fun _ => 1) 1 1 := by
  intro m a hm _
  have he : stat n m a (fun _ => 1) = ((n.count (· ≡ a [MOD m]) : ℕ) : ℝ) := by
    simp [stat,Nat.count_eq_card_filter_range]
  rw [he,Nat.count_modEq_card n hm a,mul_one]
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hr : (↑(n%m):ℝ) < m := by exact_mod_cast Nat.mod_lt n hm
  have hq : (↑(n/m):ℝ) * m + ↑(n%m) = n := by
    rw [mul_comm]; exact_mod_cast Nat.div_add_mod n m
  have h1 : (↑(n/m):ℝ) ≤ (n:ℝ)/m := (le_div_iff₀ hm').mpr (by
    linarith [show (0:ℝ) ≤ ↑(n%m) by positivity])
  have h2 : (n:ℝ)/m ≤ ↑(n/m)+1 := (div_le_iff₀ hm').mpr (by linarith)
  split <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith

theorem Approx.enlarge (h : Approx n q w v E) (he : E ≤ E') :
    Approx n q w v E' := fun m a hm hq => (h m a hm hq).trans he

theorem Approx.weaken (h : Approx n q w v E) :
    Approx n (p*q) w v E :=
  fun m a hm hq => h m a hm (Nat.coprime_mul_iff_right.mp hq).2

theorem Approx.sub (h : Approx n q w v E) (g : Approx n q w' v' E') :
    Approx n q (fun x => w x - w' x) (v-v') (E+E') := by
  intro m a hm hq
  have he : stat n m a (fun x => w x - w' x) = stat n m a w - stat n m a w' := by
    unfold stat
    rw [← sum_sub_distrib]
    exact sum_congr rfl (fun i _ => by split <;> simp_all only [sub_zero])
  rw [he,show stat n m a w - stat n m a w' - (n:ℝ)/m*(v-v') =
    (stat n m a w - (n:ℝ)/m*v) - (stat n m a w' - (n:ℝ)/m*v') by ring]
  exact (abs_sub _ _).trans (add_le_add (h m a hm hq) (g m a hm hq))

theorem Approx.add (h : Approx n q w v E) (g : Approx n q w' v' E') :
    Approx n q (fun x => w x + w' x) (v+v') (E+E') := by
  intro m a hm hq
  have he : stat n m a (fun x => w x + w' x) = stat n m a w + stat n m a w' := by
    unfold stat
    rw [← sum_add_distrib]
    exact sum_congr rfl (fun i _ => by split <;> simp_all only [add_zero])
  rw [he,show stat n m a w + stat n m a w' - (n:ℝ)/m*(v+v') =
    (stat n m a w - (n:ℝ)/m*v) + (stat n m a w' - (n:ℝ)/m*v') by ring]
  exact (abs_add_le _ _).trans (add_le_add (h m a hm hq) (g m a hm hq))

def join (m p : ℕ) (hc : m.Coprime p) (a b : ℕ) := (Nat.chineseRemainder hc a b).val

theorem join_iff {m : ℕ} (hc : m.Coprime p) (x a b : ℕ) (hb : b < p) :
    x ≡ join m p hc a b [MOD m*p] ↔ x ≡ a [MOD m] ∧ x%p = b := by
  obtain ⟨h₁,h₂⟩ := (Nat.chineseRemainder hc a b).property
  rw [← Nat.modEq_and_modEq_iff_modEq_mul hc]
  unfold join
  have h : x ≡ b [MOD p] ↔ x%p = b := by unfold Nat.ModEq; rw [Nat.mod_eq_of_lt hb]
  rw [← h]
  exact ⟨fun ⟨u,t⟩ => ⟨u.trans h₁,t.trans h₂⟩,
    fun ⟨u,t⟩ => ⟨u.trans h₁.symm,t.trans h₂.symm⟩⟩

theorem Approx.mask {R : Rules} (h : Approx n q w v E) (hp : 0 < p)
    (hc : p.Coprime q) (hr : R p ⊆ range p) :
    Approx n (p*q) (fun x => hit R p x * w x) (frac R p * v) ((R p).card*E) := by
  intro m a hm hq
  obtain ⟨hmp,hmq⟩ := Nat.coprime_mul_iff_right.mp hq
  have he : stat n m a (fun x => hit R p x*w x) =
      ∑ b ∈ R p, stat n (m*p) (join m p hmp a b) w := by
    unfold stat
    rw [sum_comm (s:=R p)]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_congr (s₁:=R p) (s₂:=R p) (g:=fun b =>
       if x ≡ a [MOD m] ∧ x%p = b then w x else 0) rfl
       (fun b hb => by simp only [join_iff hmp x a b (mem_range.mp (hr hb))])]
    by_cases hx : x ≡ a [MOD m] <;> simp [hx,hit,ite_mul]
  have hv : (n:ℝ)/m*(frac R p*v) = ∑ _b ∈ R p, (n:ℝ)/(↑(m*p):ℝ)*v := by
    rw [sum_const,nsmul_eq_mul,Nat.cast_mul]
    unfold frac
    ring
  rw [he,hv,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hd := sum_le_sum (s:=R p) (fun b _ =>
      h (m*p) (join m p hmp a b) (Nat.mul_pos hm hp) (hmq.mul_left hc))
  simpa using hd
end
end E257.Sieve

/- BandTransfer257 -/
namespace E257.Sieve
open Finset Real
noncomputable section

/-- Total number of forbidden classes in a single band, plus one. -/
def cost (R : Rules) (L : List ℕ) := 1 + load (fun p => ↑(R p).card) L
theorem cost_one (R : Rules) (L : List ℕ) : 1 ≤ cost R L := by
  refine le_add_of_nonneg_right ?_
  apply List.sum_nonneg
  intro x hx
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
  exact Nat.cast_nonneg _
theorem cost_cons (R : Rules) (p : ℕ) (L : List ℕ) :
    cost R (p::L) = cost R L + (R p).card := by
  rw [cost,cost,load_cons]; ring

variable {R : Rules} {n q : ℕ} {w : Weight} {v E : ℝ} {L : List ℕ}

theorem Approx.further (h : Approx n q w v E) {t : ℕ} (ht : q ∣ t) :
    Approx n t w v E := fun m a hm hc => h m a hm (hc.of_dvd_right ht)

theorem Approx.trunc (h : Approx n q w v E) (he : 0 ≤ E)
    (hr : ∀ p ∈ L, R p ⊆ range p)
    (hp : ∀ p ∈ L, Nat.Prime p)
    (hu : L.Nodup) (hc : L.prod.Coprime q) (k : ℕ) :
    Approx n (L.prod * q) (fun x => tr (fun p => hit R p x) k L * w x)
      (tr (frac R) k L * v) (cost R L ^ k * E) := by
  induction L generalizing k with
  | nil =>
    simpa [cost] using h
  | cons p L ih =>
    simp only [List.forall_mem_cons] at hr hp
    rw [List.nodup_cons] at hu
    rw [List.prod_cons,Nat.coprime_mul_iff_left] at hc
    rw [List.prod_cons,mul_assoc]
    have hcp : p.Coprime (L.prod * q) := by
      refine Nat.Coprime.mul_right (Nat.coprime_list_prod_right_iff.mpr ?_) hc.1
      exact fun i hi => (Nat.coprime_primes hp.1 (hp.2 i hi)).mpr
        (fun heq => hu.1 (heq.symm ▸ hi))
    have ha := ih hr.2 hp.2 hu.2 hc.2
    cases k with
    | zero =>
      simpa [tr,mul_assoc] using (h.further (dvd_mul_left q (p * L.prod)))
    | succ k =>
      have ht := (Approx.weaken (p:=p) (ha (k+1))).sub
        ((ha k).mask hp.1.pos hcp hr.1)
      simp only [tr,sub_mul,mul_assoc]
      refine ht.enlarge ?_
      have h0 := cost_one R L
      have h1 : cost R L ≤ cost R (p::L) := by
        rw [cost_cons]; exact le_add_of_nonneg_right (Nat.cast_nonneg _)
      rw [pow_succ,pow_succ]
      calc
        _ = cost R L ^ k * cost R (p::L) * E := by rw [cost_cons]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (zero_le_one.trans h0) h1 k) (zero_le_one.trans (h0.trans h1))) he

structure Band where
  ps : List ℕ
  order : ℕ
  precision : ℕ

namespace Band
def valid (B : Band) (R : Rules) : Prop :=
  (∀ p ∈ B.ps, (R p).card * 2 ≤ p) ∧
  4 * load (frac R) B.ps ≤ ((B.order:ℝ)*2)/2 - B.precision/2

def eps (B : Band) := 1 / (2:ℝ)^B.precision
def work (B : Band) (R : Rules) := cost R B.ps ^ (2*B.order+1)
def dens (B : Band) (R : Rules) := avoid (frac R) B.ps
def hi (B : Band) (f : ℕ → ℝ) := tr f (2*B.order) B.ps
def lo (B : Band) (f : ℕ → ℝ) := tr f (2*B.order+1) B.ps

theorem probs {B : Band} (h : B.valid R) (p : ℕ) (hp : p ∈ B.ps) :
    0 ≤ frac R p ∧ frac R p ≤ 1/2 := by
  unfold frac
  refine ⟨by positivity,?_⟩
  by_cases hz : p = 0
  · simp [hz]
  have hd : (0:ℝ) < p := by positivity
  have ht : ((R p).card:ℝ)*2 ≤ p := by exact_mod_cast h.1 p hp
  exact (div_le_iff₀ hd).mpr (by linarith)

theorem hi_lo {B : Band} (h : B.valid R) :
    B.dens R ≤ B.hi (frac R) ∧ B.lo (frac R) ≤ B.dens R ∧
    B.hi (frac R) - B.lo (frac R) ≤ 2*B.eps*B.hi (frac R) := by
  have hp := probs h
  have ht := bracket (f:=frac R) (L:=B.ps)
    (fun p hn => ⟨(hp p hn).1,by linarith [(hp p hn).2]⟩) B.order
  refine ⟨ht.2,ht.1,?_⟩
  have aux (k : ℕ) (hk : 2*B.order ≤ k) :
      |tr (frac R) k B.ps - B.dens R| ≤ B.eps * B.hi (frac R) := by
    have hc : 4 * load (frac R) B.ps ≤ (k:ℝ)/2 - B.precision/2 := by
      have hi : (2:ℝ)*B.order ≤ k := by exact_mod_cast hk
      linarith [h.2]
    have ha := tr_relative hp hc
    rw [eps,one_div,inv_mul_eq_div]
    exact (le_div_iff₀ (by positivity)).mpr (ha.trans ht.2)
  have h1 := (abs_le.mp (aux (2*B.order) le_rfl)).2
  have h2 := (abs_le.mp (aux (2*B.order+1) (by omega))).1
  change B.hi (frac R) - B.dens R ≤ _ at h1
  change _ ≤ B.lo (frac R) - B.dens R at h2
  linarith

theorem mass_pos {B : Band} (h : B.valid R) : 0 < B.dens R :=
  (Real.exp_pos _).trans_le (lower_prod (probs h))
theorem work_pos (B : Band) (R : Rules) : 0 < B.work R :=
  pow_pos (zero_lt_one.trans_le (cost_one R _)) _
end Band
end
end E257.Sieve

/- BandEnvelope257 -/
namespace E257.Sieve
open Finset Real
noncomputable section

abbrev Bands := List Band
def mods (s : Bands) : List ℕ := (s.map Band.ps).flatten
def mass (R : Rules) (s : Bands) := avoid (frac R) (mods s)
def out (R : Rules) (s : Bands) (x : ℕ) := avoid (fun p => hit R p x) (mods s)
def loss (s : Bands) : ℝ := (s.map fun B => 2*B.eps).sum
def expense (R : Rules) (s : Bands) : ℝ := (s.map fun B => 3*B.work R).prod

structure Valid (R : Rules) (s : Bands) : Prop where
  prime : ∀ p ∈ mods s, Nat.Prime p
  once : (mods s).Nodup
  residues : ∀ p ∈ mods s, R p ⊆ range p
  band : ∀ B ∈ s, B.valid R

variable {R : Rules} {n : ℕ} {B : Band} {s : Bands}

@[simp] theorem mods_cons : mods (B::s) = B.ps ++ mods s := by simp [mods]
@[simp] theorem mass_cons : mass R (B::s) = B.dens R * mass R s := by
  simp [mass,avoid,Band.dens]
@[simp] theorem out_cons (x : ℕ) :
    out R (B::s) x = avoid (fun p => hit R p x) B.ps * out R s x := by simp [out,avoid]
@[simp] theorem loss_cons : loss (B::s) = 2*B.eps+loss s := by simp [loss]
@[simp] theorem expense_cons : expense R (B::s) = 3*B.work R * expense R s := by simp [expense]

theorem Valid.tail (h : Valid R (B::s)) : Valid R s where
  prime p hp := h.prime p (by simp [hp])
  once := (List.nodup_append.mp (mods_cons ▸ h.once)).2.1
  residues p hp := h.residues p (by simp [hp])
  band i hi := h.band i (by simp [hi])

theorem Valid.mass_pos (h : Valid R s) : 0 < mass R s := by
  induction s with
  | nil => exact zero_lt_one
  | cons B s ih =>
    rw [mass_cons]
    exact mul_pos (Band.mass_pos (h.band B (by simp))) (ih h.tail)

theorem expense_pos (R : Rules) (s : Bands) : 0 < expense R s := by
  induction s with
  | nil => exact zero_lt_one
  | cons B s ih =>
    rw [expense_cons]
    exact mul_pos (mul_pos (by norm_num) (B.work_pos R)) ih

theorem hit_mem (R : Rules) (x p : ℕ) : 0 ≤ hit R p x ∧ hit R p x ≤ 1 := by
  unfold hit; split <;> simp

theorem out_nonneg (R : Rules) (s : Bands) (x : ℕ) : 0 ≤ out R s x :=
  (avoid_mem (L:=mods s) (f:=fun p => hit R p x) fun p _ => hit_mem R x p).1

/-- The upper weight U bounds the survival indicator. D bounds its excess.
    The last two fields control the exact independent-model masses. -/
structure Envelope (n : ℕ) (R : Rules) (s : Bands) where
  U : Weight
  D : Weight
  u : ℝ
  d : ℝ
  above : ∀ x, out R s x ≤ U x
  gap : ∀ x, U x - out R s x ≤ D x
  upper : Approx n (mods s).prod U u (expense R s)
  err : Approx n (mods s).prod D d (expense R s)
  major : mass R s ≤ u
  slack : u - mass R s ≤ loss s * u
  small : d ≤ loss s * u

theorem transfer {w : Weight} {v : ℝ} (h : Valid R (B::s))
    (hw : Approx n (mods s).prod w v (expense R s)) (k : ℕ) (hk : k ≤ 2*B.order+1) :
    Approx n (mods (B::s)).prod
      (fun x => tr (fun p => hit R p x) k B.ps * w x)
      (tr (frac R) k B.ps * v) (B.work R * expense R s) := by
  have hpr : ∀ p ∈ B.ps, Nat.Prime p := fun p hp => h.prime p (by simp [hp])
  have hd := List.nodup_append.mp (show (B.ps ++ mods s).Nodup by rw [← mods_cons]; exact h.once)
  have hc : B.ps.prod.Coprime (mods s).prod := by
    apply Nat.coprime_list_prod_left_iff.mpr
    intro p hp
    apply Nat.coprime_list_prod_right_iff.mpr
    intro i hi
    exact (Nat.coprime_primes (hpr p hp) (h.tail.prime i hi)).mpr
      (hd.2.2 p hp i hi)
  rw [mods_cons,List.prod_append]
  exact (hw.trunc (expense_pos R s).le (fun p hp => h.residues p (by simp [hp]))
    hpr hd.1 hc k).enlarge
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (cost_one R _) hk) (expense_pos R s).le)

def Envelope.start (n : ℕ) (R : Rules) : Envelope n R [] where
  U := fun _ => 1
  D := fun _ => 0
  u := 1
  d := 0
  above _ := le_rfl
  gap _ := sub_self _ |>.le
  upper := flat n 1
  err := by intro m a _ _; simp [stat,expense]
  major := le_rfl
  slack := by simp [mass,mods,loss]
  small := by simp [loss]

theorem gap_combine {a h l v u d : ℝ} (ha : 0 ≤ a) (hv : 0 ≤ v)
    (hlo : l ≤ a) (hhi : a ≤ h) (hu : v ≤ u) (hd : u-v ≤ d) :
    h*u - a*v ≤ h*d + (h*u-l*u) := by
  have h1 := mul_le_mul_of_nonneg_left hd (ha.trans hhi)
  have h2 := mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr hhi)
  have h3 := mul_le_mul_of_nonneg_right hlo (hv.trans hu)
  linarith

def Envelope.step (h : Valid R (B::s)) (z : Envelope n R s) : Envelope n R (B::s) := by
  let H := fun x => B.hi (fun p => hit R p x)
  let L := fun x => B.lo (fun p => hit R p x)
  have hb := h.band B (by simp)
  obtain ⟨hm,hl,hgap⟩ := Band.hi_lo hb
  have h0 := (Band.mass_pos hb).le
  have hv := h.tail.mass_pos.le
  have hU := hv.trans z.major
  have hH := h0.trans hm
  have hcost := mul_nonneg (B.work_pos R).le (expense_pos R s).le
  have hsm : B.hi (frac R)*z.u - B.dens R*mass R s ≤
      (2*B.eps + loss s) * (B.hi (frac R)*z.u) := by
    have h1 := mul_le_mul_of_nonneg_right hgap hU
    have h2 := mul_le_mul_of_nonneg_left z.slack hH
    have h3 := mul_le_mul_of_nonneg_right hl hU
    have h4 := mul_le_mul_of_nonneg_left z.major (sub_nonneg.mpr hm)
    linarith
  refine ⟨fun x => H x*z.U x,fun x => H x*z.D x + (H x*z.U x-L x*z.U x),
    B.hi (frac R)*z.u,B.hi (frac R)*z.d+(B.hi (frac R)*z.u-B.lo (frac R)*z.u),
    ?_,?_,?_,?_,?_,?_,?_⟩
  · intro x
    rw [out_cons]
    have htop := bracket (L:=B.ps) (f:=fun p => hit R p x) (fun p _ => hit_mem R x p) B.order
    have hm' := (avoid_mem (L:=B.ps) (f:=fun p => hit R p x) (fun p _ => hit_mem R x p)).1
    exact mul_le_mul htop.2 (z.above x) (out_nonneg R s x) (hm'.trans htop.2)
  · intro x
    rw [out_cons]
    have htop := bracket (L:=B.ps) (f:=fun p => hit R p x) (fun p _ => hit_mem R x p) B.order
    exact gap_combine (avoid_mem (fun p _ => hit_mem R x p)).1 (out_nonneg R s x)
      htop.1 htop.2 (z.above x) (z.gap x)
  · rw [expense_cons]
    exact (transfer h z.upper _ (Nat.le_succ _)).enlarge (by linarith)
  · rw [expense_cons]
    refine ((transfer h z.err _ (Nat.le_succ _)).add
      ((transfer h z.upper _ (Nat.le_succ _)).sub (transfer h z.upper _ le_rfl))).enlarge ?_
    linarith
  · rw [mass_cons]; exact mul_le_mul hm z.major hv hH
  · rw [mass_cons,loss_cons]; exact hsm
  · rw [loss_cons]
    have h1 := mul_le_mul_of_nonneg_right hgap hU
    have h2 := mul_le_mul_of_nonneg_left z.small hH
    linarith

def envelope (n : ℕ) (h : Valid R s) : Envelope n R s := by
  induction s with
  | nil => exact Envelope.start n R
  | cons B s ih => exact (ih h.tail).step h
end
end E257.Sieve

/- BandCount257 -/
namespace E257.Sieve
open Finset Real
noncomputable section
open scoped Classical

def survivors (n : ℕ) (R : Rules) (s : Bands) :=
  (range n).filter fun x => ∀ p ∈ mods s, x%p ∉ R p
def classCount (S : Finset ℕ) (m a : ℕ) : ℝ :=
  ↑(S.filter (fun x => x ≡ a [MOD m])).card

variable {R : Rules} {s : Bands} {n m a : ℕ}

theorem avoid_indicator (R : Rules) (x : ℕ) (L : List ℕ) :
    avoid (fun p => hit R p x) L = if ∀ p ∈ L, x%p ∉ R p then 1 else 0 := by
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [avoid_cons,ih]
    by_cases hp : x%p ∈ R p <;> simp [hit,hp]

theorem stat_survivors (n m a : ℕ) (R : Rules) (s : Bands) :
    stat n m a (out R s) = classCount (survivors n R s) m a := by
  unfold stat out survivors classCount
  rw [filter_filter,← sum_boole]
  refine sum_congr rfl fun x _ => ?_
  rw [avoid_indicator]
  by_cases hx : x ≡ a [MOD m] <;> simp [hx]

theorem stat_total (n : ℕ) (R : Rules) (s : Bands) :
    stat n 1 0 (out R s) = (survivors n R s).card := by
  rw [stat_survivors]
  simp [classCount,Nat.modEq_one]

theorem stat_le {w w' : Weight} (h : ∀ x, w x ≤ w' x) :
    stat n m a w ≤ stat n m a w' :=
  sum_le_sum fun x _ => by split; exact h x; exact le_rfl

theorem upper_class (h : Valid R s) (hs : loss s ≤ 1/4) (hm : 0 < m)
    (hcop : m.Coprime (mods s).prod) (n a : ℕ) :
    classCount (survivors n R s) m a ≤ (n:ℝ)/m * (2*mass R s) + expense R s := by
  let z := envelope n h
  rw [← stat_survivors]
  refine (stat_le z.above).trans ?_
  have hu := h.mass_pos.le.trans z.major
  have h1 : z.u ≤ 2*mass R s := by
    linarith [mul_le_mul_of_nonneg_right hs hu,z.slack,h.mass_pos]
  have h2 := (abs_le.mp (z.upper m a hm hcop)).2
  linarith [mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ (n:ℝ)/m by positivity)]

theorem lower_total (h : Valid R s) (hs : loss s ≤ 1/4)
    (he : 8*expense R s ≤ n*mass R s) :
    n*mass R s ≤ 2*(survivors n R s).card := by
  let z := envelope n h
  have hu := h.mass_pos.le.trans z.major
  have h1 : z.u-z.d ≥ 3/4 * mass R s := by
    linarith [mul_le_mul_of_nonneg_right hs hu,z.small,z.major]
  have h2 := (abs_le.mp (z.upper 1 0 (by decide) (Nat.coprime_one_left _))).1
  have h3 := (abs_le.mp (z.err 1 0 (by decide) (Nat.coprime_one_left _))).2
  rw [Nat.cast_one,div_one] at h2 h3
  have h4 : stat n 1 0 z.U - stat n 1 0 (out R s) ≤ stat n 1 0 z.D := by
    unfold stat
    rw [← sum_sub_distrib]
    exact sum_le_sum fun x _ => by simp only [Nat.modEq_one,ite_true]; exact z.gap x
  rw [stat_total] at h4
  linarith [mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) n)]

def keep (m p : ℕ) := decide (m.Coprime p)
def remove (s : Bands) (m : ℕ) := s.map fun B => {B with ps := B.ps.filter (keep m)}
@[simp] theorem mods_remove : mods (remove s m) = (mods s).filter (keep m) := by
  induction s with
  | nil => rfl
  | cons B s ih =>
    simp only [remove,List.map_cons,mods_cons,List.filter_append] at *
    rw [ih]

theorem load_filter (f : ℕ → ℝ) (hf : ∀ p, 0 ≤ f p) (L : List ℕ) (g : ℕ → Bool) :
    load f (L.filter g) ≤ load f L := by
  refine (List.filter_sublist.map f).sum_le_sum ?_
  intro x hx
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hx
  exact hf p

theorem Valid.remove_mod (h : Valid R s) (m : ℕ) : Valid R (remove s m) := by
  constructor
  · rw [mods_remove]
    exact fun p hp => h.prime p (List.mem_filter.mp hp).1
  · rw [mods_remove]; exact h.once.filter _
  · rw [mods_remove]
    exact fun p hp => h.residues p (List.mem_filter.mp hp).1
  · intro i hi
    obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hi
    exact ⟨fun p hp => (h.band B hB).1 p (List.mem_filter.mp hp).1,
      (mul_le_mul_of_nonneg_left (load_filter (frac R) (fun _ => by unfold frac; positivity)
        B.ps (keep m)) (by norm_num : (0:ℝ) ≤ 4)).trans (h.band B hB).2⟩

theorem expense_remove (s : Bands) (R : Rules) (m : ℕ) :
    expense R (remove s m) ≤ expense R s := by
  induction s with
  | nil => exact le_rfl
  | cons B s ih =>
    change expense R ({B with ps := B.ps.filter (keep m)} :: remove s m) ≤ _
    rw [expense_cons,expense_cons]
    refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ (by norm_num))
      ih (expense_pos _ _).le (mul_nonneg (by norm_num) (B.work_pos R).le)
    exact pow_le_pow_left₀ (zero_le_one.trans (cost_one _ _))
      (add_le_add_right (load_filter (fun p => ((R p).card:ℝ)) (fun _ => Nat.cast_nonneg _)
        B.ps (keep m)) 1) _

theorem valid_frac (h : Valid R s) : ∀ p ∈ mods s, 0 ≤ frac R p ∧ frac R p ≤ 1/2 := by
  intro p hp
  obtain ⟨L,hL,hp⟩ := List.mem_flatten.mp hp
  obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hL
  exact Band.probs (h.band B hB) _ hp

theorem filter_mass {L : List ℕ} {f : ℕ → ℝ} (h : ∀ p ∈ L, 0 ≤ f p ∧ f p ≤ 1/2)
    (g : ℕ → Bool) : avoid f (L.filter g) ≤
      (2:ℝ)^(L.filter (fun p => !(g p))).length * avoid f L := by
  induction L with
  | nil => simp
  | cons p L ih =>
    simp only [List.forall_mem_cons] at h
    have hp : 0 ≤ 1-f p := by linarith [h.1]
    have he := ih h.2
    cases hg : g p with
    | true =>
      simp only [List.filter_cons,hg,Bool.not_true,ite_true,Bool.false_eq_true,ite_false,avoid_cons]
      exact (mul_le_mul_of_nonneg_left he hp).trans_eq (by ring)
    | false =>
      simp only [List.filter_cons,hg,Bool.not_false,ite_true,Bool.false_eq_true,ite_false,
        avoid_cons,List.length_cons,pow_succ]
      refine he.trans ?_
      have ht := (lower_prod h.2).trans' (exp_pos _).le
      have h1 := mul_le_mul_of_nonneg_right (show 1 ≤ 2*(1-f p) by linarith [h.1])
        (mul_nonneg (show 0 ≤ (2:ℝ)^(L.filter (fun p => !(g p))).length by positivity) ht)
      linarith

theorem mass_remove (h : Valid R s) (hm : 0 < m) :
    mass R (remove s m) ≤ (2:ℝ)^m.primeFactors.card * mass R s := by
  let T := (mods s).filter (fun p => !(keep m p))
  have ht : T.toFinset ⊆ m.primeFactors := by
    intro p hp
    obtain ⟨h1,h2⟩ := List.mem_filter.mp (List.mem_toFinset.mp hp)
    have hpr := h.prime p h1
    have hn : ¬m.Coprime p := by simpa [keep] using h2
    exact Nat.mem_primeFactors.mpr ⟨hpr,by_contra fun hd =>
        hn (hpr.coprime_iff_not_dvd.mpr hd).symm,hm.ne'⟩
  have hh : T.length ≤ m.primeFactors.card := by
    rw [← List.toFinset_card_of_nodup (show T.Nodup from h.once.filter _)]
    exact card_le_card ht
  rw [mass,mods_remove]
  exact (filter_mass (valid_frac h) (keep m)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hh) h.mass_pos.le)

theorem upper_all (h : Valid R s) (hs : loss s ≤ 1/4) (hm : 0 < m) (n a : ℕ) :
    classCount (survivors n R s) m a ≤
      (n:ℝ)/m * (2 * (2^m.primeFactors.card * mass R s)) + expense R s := by
  have hcop : m.Coprime (mods (remove s m)).prod := by
    rw [mods_remove]
    exact Nat.coprime_list_prod_right_iff.mpr fun p hp => by
      simpa [keep] using (List.mem_filter.mp hp).2
  have hl : loss (remove s m) = loss s := by simp [loss,remove,Function.comp_def,Band.eps]
  have hz : survivors n R s ⊆ survivors n R (remove s m) := by
    intro x hx
    obtain ⟨hh,ht⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hh,fun p hp => ht p (by
      rw [mods_remove] at hp; exact (List.mem_filter.mp hp).1)⟩
  have h₁ := upper_class (h.remove_mod m) (hl ▸ hs) hm hcop n a
  have h₂ : classCount (survivors n R s) m a ≤ classCount (survivors n R (remove s m)) m a :=
    Nat.cast_le.mpr (card_le_card (filter_subset_filter _ hz))
  exact h₂.trans (h₁.trans (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (mass_remove h hm) (by norm_num)) (by positivity))
    (expense_remove s R m)))

/-- Uniform counting estimate, with error in the units of a probability.
    All subsequent uses of the sieve may share this finite interface. -/
structure Residues (S : Finset ℕ) (err : ℝ) : Prop where
  nonempty : S.Nonempty
  estimate : ∀ m a : ℕ, 0 < m → classCount S m a ≤
    (4 * (2:ℝ)^m.primeFactors.card / m + err) * S.card

theorem finite_sieve (h : Valid R s) (hs : loss s ≤ 1/4)
    (he : 8*expense R s ≤ n*mass R s) {err : ℝ} (h0 : 0 ≤ err)
    (herr : 2*expense R s ≤ err * (n*mass R s)) :
    n*mass R s ≤ 2*(survivors n R s).card ∧ Residues (survivors n R s) err := by
  have hd := lower_total h hs he
  have hpos : (0:ℝ) < (survivors n R s).card := by linarith [expense_pos R s]
  refine ⟨hd,card_pos.mp (by exact_mod_cast hpos),?_⟩
  intro m a hm
  refine (upper_all h hs hm n a).trans ?_
  have hE := mul_le_mul_of_nonneg_left hd h0
  have hM := mul_le_mul_of_nonneg_left hd
    (show 0 ≤ 2 * (2:ℝ)^m.primeFactors.card / m by positivity)
  rw [add_mul]
  apply add_le_add _ (by linarith)
  convert hM using 1 <;> ring
end
end E257.Sieve

/- PrimeBand257 -/
namespace E257.Sieve
noncomputable section
open Real Finset

theorem divisor_logs {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p) (n : ℕ) (hn : 0 < n) :
    ∑ p ∈ P, (if p ∣ n then log p else 0) ≤ log n := by
  rw [← sum_filter]
  have hs : P.filter (· ∣ n) ⊆ n.primeFactors :=
    fun p h => Nat.mem_primeFactors.mpr ⟨hp p (mem_filter.mp h).1,(mem_filter.mp h).2, hn.ne'⟩
  refine (sum_le_sum_of_subset_of_nonneg hs ?_).trans ?_
  · intro p h _
    exact log_nonneg (by exact_mod_cast (Nat.mem_primeFactors.mp h).1.one_lt.le)
  · have hpos : ∀ p ∈ n.primeFactors, 0 < (p:ℝ) := fun p h => by
      exact_mod_cast (Nat.mem_primeFactors.mp h).1.pos
    rw [← Real.log_prod (fun p h => (hpos p h).ne')]
    apply log_le_log (prod_pos hpos)
    rw [← Nat.cast_prod]
    exact_mod_cast Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)

theorem weighted_primes {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    {n : ℕ} (hn : 0 < n) (hs : ∀ p ∈ P, p ≤ n) :
    ∑ p ∈ P, log p / p ≤ 2*log n := by
  have h0 : (0:ℝ) < n := by exact_mod_cast hn
  have h := sum_le_sum (s:=range n) (fun i hi => (divisor_logs hp (i+1) (by omega)).trans
    (log_le_log (by positivity) (show ((i+1:ℕ):ℝ) ≤ n by exact_mod_cast mem_range.mp hi)))
  rw [sum_comm,sum_const,card_range,nsmul_eq_mul] at h
  apply le_of_mul_le_mul_left _ h0
  rw [mul_sum,← mul_left_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2))
  rw [mul_sum]
  refine sum_le_sum fun p hP => ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul,Nat.card_multiples]
  have pp := hp p hP
  have qp : 0 < n / p := Nat.div_pos (hs p hP) pp.pos
  have hh : (n:ℝ) ≤ (2:ℝ)*↑(n/p)*p := by
    have hl := Nat.mul_le_mul_left p (show 1 ≤ n/p from qp)
    have hx := Nat.mod_lt n pp.pos
    have hy := Nat.mod_add_div n p
    have hz : n ≤ 2*(n/p)*p := by rw [mul_assoc,mul_comm (n/p)]; omega
    exact_mod_cast hz
  have hlog := log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast pp.one_lt.le)
  have hh' := mul_le_mul_of_nonneg_right
    ((div_le_iff₀ (show (0:ℝ) < p by exact_mod_cast pp.pos)).mpr hh) hlog
  convert hh' using 1 <;> ring

theorem prime_band_bound {P : Finset ℕ} (hp : ∀ p ∈ P, Nat.Prime p)
    {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hr : x ≤ 16*y)
    (hs : ∀ p ∈ P, exp y < p ∧ (p:ℝ) ≤ exp x) :
    ∑ p ∈ P, (1:ℝ)/p ≤ 32 := by
  let n := ⌊exp x⌋₊
  have hn : 1 ≤ n := Nat.le_floor (by simpa using Real.one_le_exp hx.le)
  have ht := weighted_primes hp hn (fun p h => Nat.le_floor (hs p h).2)
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hlog : log n ≤ x := Real.log_le_iff_le_exp hn' |>.mpr (Nat.floor_le (exp_pos x).le)
  apply le_of_mul_le_mul_left _ hy
  rw [mul_sum]
  refine le_trans (b:=∑ p ∈ P, log p / p) ?_ (by linarith)
  refine sum_le_sum fun p h => ?_
  have hh : y < log p := (Real.lt_log_iff_exp_lt (by exact_mod_cast (hp p h).pos)).mpr (hs p h).1
  rw [← mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right hh.le (by positivity)

theorem total_weight {P : Finset ℕ} {R : Rules} {F : ℕ → ℝ} {D : ℝ}
    (hr : ∀ p ∈ P, ((R p).card:ℝ) ≤ D) (hf : ∀ p ∈ P, 0 ≤ F p) :
    load (fun p => ((R p).card:ℝ) * F p) P.toList ≤ D * ∑ p ∈ P, F p := by
  rw [load,Finset.sum_map_toList,mul_sum]
  exact sum_le_sum (fun p hp => mul_le_mul_of_nonneg_right (hr p hp) (hf p hp))

theorem band_load {P : Finset ℕ} {R : Rules} {D : ℝ} (hd : 0 ≤ D)
    (hr : ∀ p ∈ P, ((R p).card:ℝ) ≤ D)
    (hprime : ∑ p ∈ P, (1:ℝ)/p ≤ 32) : load (frac R) P.toList ≤ 32*D := by
  have h := total_weight (F:=fun p => (1:ℝ)/p) hr (fun _ _ => by positivity)
  rw [show frac R = (fun p => ((R p).card:ℝ)*(1/p)) by ext; simp [frac,div_eq_mul_inv]]
  exact h.trans (by rw [mul_comm (32:ℝ)]; exact mul_le_mul_of_nonneg_left hprime hd)

theorem band_cost {P : Finset ℕ} {R : Rules} {D x : ℝ} (hd : 0 ≤ D)
    (hr : ∀ p ∈ P, ((R p).card:ℝ) ≤ D)
    (hp : ∀ p ∈ P, p > 0 ∧ (p:ℝ) ≤ exp x) :
    cost R P.toList ≤ 1+D*exp x := by
  have h := total_weight (F:=fun _ => 1) hr (fun _ _ => zero_le_one)
  simp only [mul_one,sum_const,nsmul_eq_mul] at h
  have hs : P ⊆ Icc 1 ⌊exp x⌋₊ :=
    fun p hP => mem_Icc.mpr ⟨(hp p hP).1,Nat.le_floor (hp p hP).2⟩
  have hc := card_le_card hs
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hc
  exact add_le_add_right (h.trans (mul_le_mul_of_nonneg_left
    ((Nat.cast_le.mpr hc).trans (Nat.floor_le (exp_pos _).le)) hd)) _
end
end E257.Sieve

/- BandScale257 -/
namespace E257.Sieve
noncomputable section
open Real Finset

def divisor (J k : ℕ) : ℝ :=
  if k < J then (k:ℝ)^4 else (J:ℝ)^4*2^(k-J)

def reserve (J k : ℕ) : ℝ :=
  if k < J then 2/(k:ℝ)+4/(J:ℝ)^3
  else (2*↑(k-J)+4)/((J:ℝ)^3 * 2^(k-J))

def cut (T : ℝ) (N J k : ℕ) : ℝ := T / (200000 * N * divisor J k)
def Z (T : ℝ) (N J k : ℕ) := exp (cut T N J k)

variable {T : ℝ} {N J k : ℕ}

theorem divisor_low (h : k ≤ J) : divisor J k = (k:ℝ)^4 := by
  rcases h.eq_or_lt with rfl|h'
  · simp [divisor]
  · simp [divisor,h']

theorem divisor_pos (hJ : 0 < J) (hk : 0 < k) : 0 < divisor J k := by
  unfold divisor; split <;> positivity

theorem divisor_step (hk : 0 < k) :
    divisor J k ≤ divisor J (k+1) ∧ divisor J (k+1) ≤ 16 * divisor J k := by
  by_cases h : k < J
  · rw [divisor_low h.le,divisor_low h]
    push_cast
    have ht : (1:ℝ) ≤ k := by exact_mod_cast hk
    constructor
    · gcongr; linarith
    · rw [show 16*(k:ℝ)^4 = (2*k)^4 by ring]
      gcongr; linarith
  · rw [divisor,divisor,ite_eq_right h,ite_eq_right (show ¬ k+1 < J by omega),
        show k+1-J=k-J+1 by omega,pow_succ (2:ℝ)]
    constructor <;> linarith [show 0 ≤ (J:ℝ)^4 * 2^(k-J) by positivity]

theorem cut_pos (ht : 0 < T) (hn : 0 < N) (hJ : 0 < J) (hk : 0 < k) :
    0 < cut T N J k := by
  have h := divisor_pos hJ hk
  unfold cut; positivity

theorem cut_step (ht : 0 < T) (hn : 0 < N) (hJ : 0 < J) (hk : 0 < k) :
    cut T N J (k+1) ≤ cut T N J k ∧ cut T N J k ≤ 16*cut T N J (k+1) := by
  have h := divisor_pos hJ hk
  have h' := divisor_pos hJ (Nat.succ_pos k)
  obtain ⟨u,v⟩ := divisor_step (J:=J) hk
  unfold cut
  constructor
  · exact div_le_div_of_nonneg_left ht.le (by positivity) (by gcongr)
  · rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    convert mul_le_mul_of_nonneg_left v (show 0 ≤ T*(200000*N) by positivity) using 1 <;> ring

theorem Z_anti (ht : 0 < T) (hn : 0 < N) (hJ : 0 < J) {j : ℕ}
    (hj : 0 < j) (hjk : j ≤ k) : Z T N J k ≤ Z T N J j := by
  induction k,hjk using Nat.le_induction with
  | base => exact le_rfl
  | succ k h ih => exact (exp_le_exp.mpr (cut_step ht hn hJ (hj.trans_le h)).1).trans ih

theorem reserve_nn (J k : ℕ) : 0 ≤ reserve J k := by unfold reserve; split <;> positivity

theorem reserve_le (hk : 0 < k) (h : k ≤ J) : reserve J k ≤ 2/(k:ℝ)+4/(J:ℝ)^3 := by
  rcases h.eq_or_lt with rfl|h'
  · simp [reserve]; positivity
  · simp [reserve,h']

theorem reserve_start (hJ : 0 < J) : reserve J 1 ≤ 6 := by
  have h1 : (1:ℝ) ≤ J := by exact_mod_cast hJ
  have h2 := one_le_pow₀ h1 (n:=3)
  have hh : 4/(J:ℝ)^3 ≤ 4 := div_le_self (by norm_num) h2
  have h := reserve_le (k:=1) (by decide) hJ
  push_cast at h; linarith

/-- Telescoping payment for all the prime cutoffs including the geometric tail. -/
theorem reserve_step (hJ : 0 < J) (hk : 0 < k) :
    (k:ℝ) / divisor J k + reserve J (k+1) ≤ reserve J k := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hJ' : (1:ℝ) ≤ J := by exact_mod_cast hJ
  by_cases h : k < J
  · refine (add_le_add_right (reserve_le (Nat.succ_pos _) h) _).trans ?_
    rw [divisor_low h.le,reserve,ite_eq_left h]
    push_cast
    rw [← add_assoc,add_le_add_iff_right]
    field_simp
    nlinarith
  · simp only [divisor,reserve,ite_eq_right h,ite_eq_right (show ¬k+1 < J by omega),
        show k+1-J=k-J+1 by omega,pow_succ (2:ℝ)]
    rw [Nat.cast_add,Nat.cast_one]
    have h2 : (k:ℝ) = ↑(k-J)+(J:ℝ) := by exact_mod_cast (Nat.sub_add_cancel (by omega)).symm
    field_simp
    nlinarith [show (0:ℝ) ≤ ↑(k-J) by positivity]

theorem cutoff_budget (ht : 0 < T) (hn : 0 < N) (hJ : 0 < J) (hk : 0 < k) :
    (1025:ℝ) * N * k * cut T N J k + (1025*T/200000) * reserve J (k+1)
      ≤ (1025*T/200000) * reserve J k := by
  have hp := divisor_pos hJ hk
  convert mul_le_mul_of_nonneg_left (reserve_step hJ hk)
    (show (0:ℝ) ≤ 1025*T/200000 by positivity) using 1
  unfold cut
  field_simp
end
end E257.Sieve

/- BandChain257 -/
namespace E257.Sieve
open Finset Real
noncomputable section

def pool (T : ℝ) (N J k : ℕ) : Finset ℕ :=
  (Icc 1 ⌊Z T N J k⌋₊).filter fun p => p.Prime ∧ Z T N J (k+1) < p

def block (T : ℝ) (N J k : ℕ) : Band :=
  ⟨(pool T N J k).toList, 512*N*k, k+6⟩

def chain (T : ℝ) (N J : ℕ) : ℕ → ℕ → Bands
  | _,0 => []
  | k,l+1 => block T N J k :: chain T N J (k+1) l

def Admiss (T : ℝ) (N J : ℕ) (R : Rules) :=
  ∀ k : ℕ, 0 < k → k ≤ 2*J → ∀ p ∈ pool T N J k,
    R p ⊆ range p ∧ (R p).card * 2 ≤ p ∧ (R p).card ≤ N*k

variable {T : ℝ} {N J k p l : ℕ} {R : Rules}

theorem mem_pool :
    p ∈ pool T N J k ↔ p.Prime ∧ Z T N J (k+1) < p ∧ (p:ℝ) ≤ Z T N J k := by
  rw [pool,mem_filter,mem_Icc,Nat.le_floor_iff (show 0 ≤ Z T N J k from (exp_pos _).le)]
  exact ⟨fun ⟨⟨_,hu⟩,hp,hl⟩ => ⟨hp,hl,hu⟩,
    fun ⟨hp,hl,hu⟩ => ⟨⟨hp.pos,hu⟩,hp,hl⟩⟩

@[simp] theorem mem_block : p ∈ (block T N J k).ps ↔ p ∈ pool T N J k :=
  by simp [block]
theorem chain_mem (ht : 0 < T) (hn : 0 < N) (hJ : 0 < J) (hk : 0 < k) :
    p ∈ mods (chain T N J k l) ↔ p.Prime ∧ Z T N J (k+l) < p ∧ (p:ℝ) ≤ Z T N J k := by
  induction l generalizing k with
  | zero =>
    simp only [chain,mods,List.map_nil,List.flatten_nil,List.not_mem_nil,add_zero]
    exact iff_of_false id (fun h => not_lt_of_ge h.2.2 h.2.1)
  | succ l ih =>
    rw [chain,mods_cons,List.mem_append,mem_block,mem_pool,ih (by omega),
      show k+1+l=k+(l+1) by omega]
    have h1 := Z_anti ht hn hJ hk (Nat.le_succ k)
    have h2 := Z_anti ht hn hJ (Nat.succ_pos k) (show k+1 ≤ k+(l+1) by omega)
    constructor
    · rintro (⟨hp,hl,hu⟩|⟨hp,hl,hu⟩)
      · exact ⟨hp,h2.trans_lt hl,hu⟩
      · exact ⟨hp,hl,hu.trans h1⟩
    · rintro ⟨hp,hl,hu⟩
      rcases lt_or_ge (Z T N J (k+1)) (p:ℝ) with h|h
      · exact Or.inl ⟨hp,h,hu⟩
      · exact Or.inr ⟨hp,hl,h⟩

theorem Admiss.load_le (hr : Admiss T N J R) (ht : 0 < T) (hn : 0 < N)
    (hJ : 0 < J) (hk : 0 < k) (hu : k ≤ 2*J) :
    load (frac R) (block T N J k).ps ≤ 32 * ((N:ℝ)*k) := by
  apply band_load (by positivity)
  · intro p hp
    exact_mod_cast (hr k hk hu p hp).2.2
  exact prime_band_bound (fun _ h => (mem_pool.mp h).1)
    (cut_pos ht hn hJ hk) (cut_pos ht hn hJ (Nat.succ_pos k))
    (cut_step ht hn hJ hk).2 (fun _ h => (mem_pool.mp h).2)

theorem Admiss.block_valid (hr : Admiss T N J R) (ht : 0 < T) (hn : 0 < N)
    (hJ : 0 < J) (hk : 0 < k) (hu : k ≤ 2*J) : (block T N J k).valid R := by
  refine ⟨fun p hp => (hr k hk hu p (mem_block.mp hp)).2.1,?_⟩
  have h := hr.load_le ht hn hJ hk hu
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hh : (k:ℝ) ≤ N*k := by exact_mod_cast Nat.le_mul_of_pos_left k hn
  simp only [block,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_add] at *
  linarith

theorem Admiss.chain_valid (hr : Admiss T N J R) (ht : 0 < T) (hn : 0 < N)
    (hJ : 0 < J) (hk : 0 < k) (hu : k+l ≤ 2*J+1) :
    Valid R (chain T N J k l) := by
  induction l generalizing k with
  | zero =>
    rw [chain]
    exact ⟨by simp [mods],by simp [mods],by simp [mods],by simp⟩
  | succ l ih =>
    have hy : k ≤ 2*J := by omega
    have h := ih (k:=k+1) (by omega) (by omega)
    constructor
    · exact fun p hp => ((chain_mem ht hn hJ hk).mp hp).1
    · rw [chain,mods_cons,List.nodup_append]
      refine ⟨Finset.nodup_toList _,h.once,?_⟩
      intro p hp q hq he
      have h1 := (mem_pool.mp (mem_block.mp hp)).2.1
      have h2 := ((chain_mem ht hn hJ (Nat.succ_pos k)).mp hq).2.2
      exact not_lt_of_ge h2 (he ▸ h1)
    · rw [chain,mods_cons]
      intro p hp
      rcases List.mem_append.mp hp with hp|hp
      · exact (hr k hk hy p (mem_block.mp hp)).1
      · exact h.residues p hp
    · rw [chain]
      exact List.forall_mem_cons.mpr ⟨hr.block_valid ht hn hJ hk hy,h.band⟩

theorem chain_loss (T : ℝ) (N J k l : ℕ) :
    loss (chain T N J k l) ≤ 4/(2:ℝ)^(k+6) := by
  induction l generalizing k with
  | zero =>
    change (0:ℝ) ≤ _
    positivity
  | succ l ih =>
    rw [chain,loss_cons]
    refine (add_le_add_right (ih (k+1)) _).trans ?_
    rw [Band.eps,show (block T N J k).precision = k+6 by rfl,
        show k+1+6=k+6+1 by omega,pow_succ (2:ℝ) (k+6)]
    field_simp
    norm_num
end
end E257.Sieve

/- BandBudget257 -/
namespace E257.Sieve
open Finset Real
noncomputable section
variable {T : ℝ} {N J k l : ℕ} {R : Rules}

def charge (N J : ℕ) : ℝ := 2000*(2*(N:ℝ)*J)^2

theorem charge_le (hn : 0 < N) (hJ : 0 < J) (hu : k ≤ 2*J) :
    64*((N:ℝ)*k) ≤ charge N J ∧ 3+1025*((N:ℝ)*k)^2 ≤ charge N J := by
  have hk : (k:ℝ) ≤ 2*J := by exact_mod_cast hu
  have h0 : (1:ℝ) ≤ 2*N*J := by exact_mod_cast (show 1 ≤ 2*N*J from
    Nat.mul_pos (Nat.mul_pos (by decide) hn) hJ)
  have h1 : (N:ℝ)*k ≤ 2*N*J := by nlinarith [mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α:=ℝ) N)]
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  unfold charge
  constructor <;> nlinarith

theorem Admiss.work_le (hr : Admiss T N J R) (ht : 0 < T) (hn : 0 < N)
    (hJ : 0 < J) (hk : 0 < k) (hu : k ≤ 2*J) :
    3*(block T N J k).work R ≤ exp (charge N J + 1025*N*k*cut T N J k) := by
  let D : ℝ := N*k
  let x := cut T N J k
  let B := block T N J k
  have hd : 1 ≤ D := by unfold D; exact_mod_cast (show 1 ≤ N*k from Nat.mul_pos hn hk)
  have hx := cut_pos ht hn hJ hk
  have hc : cost R B.ps ≤ exp (D+x) := by
    have ha : ∀ p ∈ pool T N J k, ((R p).card : ℝ) ≤ D := fun p hp => by
      unfold D; exact_mod_cast (hr k hk hu p hp).2.2
    refine (band_cost (zero_le_one.trans hd) ha
      (fun _ h => ⟨(mem_pool.mp h).1.pos,(mem_pool.mp h).2.2⟩)).trans ?_
    rw [Real.exp_add]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (add_one_le_exp D) (exp_pos _).le)
    have h1 : 1 ≤ exp x := Real.one_le_exp hx.le
    linarith
  have hpow := pow_le_pow_left₀ (zero_le_one.trans (cost_one R B.ps)) hc (2*B.order+1)
  rw [← Real.exp_nat_mul] at hpow
  have h3 : 3 ≤ exp 3 := by linarith [add_one_le_exp 3]
  refine (mul_le_mul h3 hpow (B.work_pos R).le (exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  have ha : ((2*B.order+1:ℕ):ℝ) ≤ 1025*D := by
    simp only [B,block,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    unfold D at *
    linarith
  have h1 := mul_le_mul_of_nonneg_right ha (show 0 ≤ D+x by change 0 ≤ D + cut T N J k; linarith)
  unfold D x at *
  linarith [(charge_le hn hJ hu).2]

theorem Admiss.estimates (hr : Admiss T N J R) (ht : 0 < T) (hn : 0 < N)
    (hJ : 0 < J) (hk : 0 < k) (hu : k+l ≤ 2*J+1) :
    exp (-(l:ℝ)*charge N J) ≤ mass R (chain T N J k l) ∧
    expense R (chain T N J k l) ≤ exp (l*charge N J + (1025*T/200000)*reserve J k) := by
  induction l generalizing k with
  | zero =>
    simp only [chain,Nat.cast_zero,neg_zero,zero_mul,zero_add,Real.exp_zero]
    refine ⟨le_rfl,?_⟩
    exact Real.one_le_exp (mul_nonneg (by positivity) (reserve_nn J k))
  | succ l ih =>
    have hy : k ≤ 2*J := by omega
    obtain ⟨hv,he⟩ := ih (k:=k+1) (by omega) (by omega)
    rw [chain,mass_cons,expense_cons]
    push_cast
    constructor
    · have hm : exp (-charge N J) ≤ (block T N J k).dens R := by
        refine le_trans (Real.exp_le_exp.mpr ?_) (lower_prod
          (Band.probs (hr.block_valid ht hn hJ hk hy)))
        linarith [(charge_le hn hJ hy).1,hr.load_le ht hn hJ hk hy]
      rw [show -((l:ℝ)+1)*charge N J = -charge N J + -(l:ℝ)*charge N J by ring,Real.exp_add]
      exact mul_le_mul hm hv (exp_pos _).le ((exp_pos _).le.trans hm)
    · refine (mul_le_mul (hr.work_le ht hn hJ hk hy) he (expense_pos _ _).le
        (exp_pos _).le).trans ?_
      rw [← Real.exp_add,Real.exp_le_exp]
      linarith [cutoff_budget ht hn hJ hk]

def bands (T : ℝ) (N J : ℕ) := chain T N J 1 (2*J)

def Room (T : ℝ) (N J : ℕ) := 1000000*(N:ℝ)^2 * (J:ℝ)^3 ≤ T

theorem Room.big (h : Room T N J) (hn : 0 < N) (hJ : 0 < J) : 100 ≤ T := by
  have h1 : (1:ℝ) ≤ (N:ℝ)^2 := one_le_pow₀ (by exact_mod_cast hn)
  have h2 : (1:ℝ) ≤ (J:ℝ)^3 := one_le_pow₀ (by exact_mod_cast hJ)
  unfold Room at h
  linarith [mul_le_mul h1 h2 zero_le_one (by positivity)]

theorem Admiss.bounds (hr : Admiss T N J R) (hn : 0 < N) (hJ : 0 < J) (h : Room T N J) :
    exp (-T/50) ≤ mass R (bands T N J) ∧ expense R (bands T N J) ≤ exp (T/10) := by
  have ht : 0 < T := by linarith [h.big hn hJ]
  obtain ⟨hv,he⟩ := hr.estimates (l:=2*J) ht hn hJ (show 0<1 by decide) (by omega)
  refine ⟨le_trans (Real.exp_le_exp.mpr ?_) hv, he.trans (Real.exp_le_exp.mpr ?_)⟩
  · unfold Room at h
    unfold charge
    push_cast
    linarith
  · unfold Room at h
    unfold charge
    push_cast
    linarith [mul_le_mul_of_nonneg_left (reserve_start hJ) ht.le]

/-- Lemma 3(i), finite version. Set T = log P. The sufficient condition
    Room follows uniformly from N ≤ T^(1/10), J = ceil(100 log T)
    for all sufficiently large T. -/
theorem residue_sieve (hr : Admiss T N J R) (hn : 0 < N) (hJ : 0 < J)
    (h : Room T N J) {n : ℕ} (hlen : exp (98*T/100) ≤ n) :
    n*mass R (bands T N J) ≤ 2*(survivors n R (bands T N J)).card ∧
    Residues (survivors n R (bands T N J)) (exp (-3*T/4)) := by
  have h100 := h.big hn hJ
  have ht : 0 < T := by linarith
  have hv : Valid R (bands T N J) := hr.chain_valid ht hn hJ (by decide) (by omega)
  have hl : loss (bands T N J) ≤ 1/4 := (chain_loss T N J 1 (2*J)).trans (by norm_num)
  obtain ⟨hm,he⟩ := hr.bounds hn hJ h
  have hmain : exp (96*T/100) ≤ n*mass R (bands T N J) := by
    rw [show 96*T/100 = 98*T/100 + -T/50 by ring,Real.exp_add]
    exact mul_le_mul hlen hm (exp_pos _).le (Nat.cast_nonneg _)
  have h8 : 8*expense R (bands T N J) ≤ exp (-3*T/4) * (n*mass R (bands T N J)) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hmain (exp_pos _).le)
    have h1 : 8 ≤ exp (T/10) := by linarith [add_one_le_exp (T/10)]
    refine (mul_le_mul h1 he (expense_pos _ _).le (exp_pos _).le).trans ?_
    rw [← Real.exp_add,← Real.exp_add,Real.exp_le_exp]
    linarith
  have h8' := h8.trans (mul_le_of_le_one_left
    ((exp_pos _).le.trans hmain) (Real.exp_le_one_iff.mpr (by linarith)))
  obtain ⟨hx,hy⟩ := finite_sieve hv hl h8' (exp_pos (-3*T/4)).le
    (by linarith [expense_pos R (bands T N J)])
  exact ⟨hx,hy⟩
end
end E257.Sieve

/- SieveUniform257 -/
namespace E257.Sieve
open Finset Real Filter
noncomputable section
def depth (T : ℝ) := ⌈100 * log T⌉₊

variable {T P ε : ℝ} {N J k p n : ℕ} {R : Rules}

theorem depth_pos (ht : 1 < T) : 0 < depth T :=
  Nat.ceil_pos.mpr (mul_pos (by norm_num) (log_pos ht))

theorem last_cut (ht : 1 < T) (hn : 0 < N) (hJ : J = depth T) :
    Z T N J (1+2*J) < 2 := by
  have hJ0 : 0 < J := hJ ▸ depth_pos ht
  have hJ1 : 100 * log T ≤ J := hJ ▸ Nat.le_ceil _
  have h0 := zero_lt_one.trans ht
  have hT : T ≤ (2:ℝ)^J := by
    have hl : log T ≤ (J:ℝ)*(1/2) := by linarith [log_pos ht]
    calc
      T = exp (log T) := (exp_log h0).symm
      _ ≤ exp ((J:ℝ)*(1/2)) := exp_le_exp.mpr hl
      _ ≤ _ := by rw [exp_nat_mul]; exact pow_le_pow_left₀ (exp_pos _).le exp_half_le_two _
  have h2 : T ≤ divisor J (1+2*J) := by
    rw [divisor,ite_eq_right (by omega)]
    exact hT.trans ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show J ≤ 1+2*J-J by omega)).trans (le_mul_of_one_le_left (by positivity)
        (one_le_pow₀ (by exact_mod_cast hJ0))))
  refine lt_of_lt_of_le (exp_lt_exp.mpr ?_) exp_half_le_two
  unfold cut
  apply (div_lt_iff₀ (mul_pos (by positivity) (h0.trans_le h2))).mpr
  have hh := le_mul_of_one_le_left (h0.trans_le h2).le (show (1:ℝ) ≤ N by exact_mod_cast hn)
  linarith

theorem covered (ht : 1 < T) (hn : 0 < N) (hp : p.Prime)
    (hz : (p:ℝ) ≤ Z T N (depth T) 1) : p ∈ mods (bands T N (depth T)) :=
  (chain_mem (zero_lt_one.trans ht) hn (depth_pos ht) (show 0 < 1 by decide)).mpr
    ⟨hp,(last_cut ht hn rfl).trans_le (by exact_mod_cast hp.two_le), hz⟩

theorem regular (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, 1 < T ∧ ∀ N : ℕ, 0 < N → (N:ℝ) ≤ T^((1:ℝ)/10) →
      Room T N (depth T) ∧ 2*(depth T:ℝ)*charge N (depth T)+1 ≤ ε*T := by
  let a : ℝ := 1/10
  have ha : 0 < a := by unfold a; norm_num
  have hl := (isLittleO_log_rpow_atTop ha).def (show (0:ℝ) < 1 by norm_num)
  have ht := tendsto_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)
  filter_upwards [hl,eventually_gt_atTop (1:ℝ),
    ht.eventually (eventually_ge_atTop (1000000*(101:ℝ)^3)),
    ht.eventually (eventually_ge_atTop ((16000*(101:ℝ)^3+1)/ε))] with T hlog hT h1 h2
  refine ⟨hT,?_⟩
  intro N _ hn
  change 1000000*(101:ℝ)^3 ≤ T^((1:ℝ)/2) at h1
  change (16000*(101:ℝ)^3+1)/ε ≤ T^((1:ℝ)/2) at h2
  have h0 := zero_lt_one.trans hT
  have hu := Real.one_le_rpow hT.le ha.le
  have hs := Real.one_le_rpow hT.le (show (0:ℝ) ≤ 1/2 by norm_num)
  rw [Real.norm_of_nonneg (log_pos hT).le,Real.norm_of_nonneg (by positivity),one_mul] at hlog
  have hj : (depth T:ℝ) ≤ 101*T^a := by
    unfold depth
    linarith [Nat.ceil_lt_add_one (show (0:ℝ) ≤ 100*log T from
      mul_nonneg (by norm_num) (log_pos hT).le)]
  have hd : (N:ℝ)^2 * (depth T:ℝ)^3 ≤ 101^3 * T^((1:ℝ)/2) := by
    calc
      _ ≤ (T^a)^2 * (101*T^a)^3 := by change (N:ℝ) ≤ T^a at hn; gcongr
      _ = 101^3 * (T^a)^5 := by ring
      _ = _ := by rw [← Real.rpow_mul_natCast h0.le]; unfold a; norm_num
  have hs2 : T^((1:ℝ)/2)*T^((1:ℝ)/2) = T := by
    rw [← Real.rpow_add h0,show (1:ℝ)/2+1/2=1 by norm_num,Real.rpow_one]
  have ha1 := mul_le_mul_of_nonneg_right h1 (zero_le_one.trans hs)
  have ha2 := mul_le_mul_of_nonneg_right ((div_le_iff₀ hε).mp h2) (zero_le_one.trans hs)
  rw [hs2] at ha1
  rw [mul_right_comm _ ε,hs2] at ha2
  unfold Room charge
  constructor <;> linarith

/-- Uniform band sieve at scale P. The interval index is the offset
    from its left endpoint. Each rule consists of forbidden offsets. -/
theorem uniform_sieve (hε : 0 < ε) :
    ∀ᶠ P : ℝ in atTop, ∀ (N n : ℕ) (R : Rules), 0 < N →
      (N:ℝ) ≤ (log P)^((1:ℝ)/10) → P^((98:ℝ)/100) ≤ (n:ℝ) →
      Admiss (log P) N (depth (log P)) R →
      let S := survivors n R (bands (log P) N (depth (log P)))
      (n:ℝ)*P^(-ε) ≤ S.card ∧ Residues S (P^((-3:ℝ)/4)) := by
  filter_upwards [tendsto_log_atTop.eventually (regular hε),
    eventually_gt_atTop (0:ℝ)] with P h hp
  intro N n R hn hN hlen had S
  let T := log P
  let J := depth T
  obtain ⟨hr,hsmall⟩ := h.2 N hn hN
  have ht := zero_lt_one.trans h.1
  have hj := depth_pos h.1
  have hlen' : exp (98*T/100) ≤ (n:ℝ) := by
    rw [Real.rpow_def_of_pos hp] at hlen
    convert hlen using 2; unfold T; ring
  obtain ⟨hc,he⟩ := residue_sieve had hn hj hr hlen'
  refine ⟨?_,?_⟩
  · have hv := (had.estimates (k:=1) (l:=2*J) ht hn hj (by decide) (by unfold J T; omega)).1
    have h2 : 2 * P^(-ε) ≤ mass R (bands T N J) := by
      refine le_trans ?_ hv
      rw [Real.rpow_def_of_pos hp]
      have h21 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
      refine (mul_le_mul_of_nonneg_right h21 (exp_pos _).le).trans ?_
      rw [← Real.exp_add,Real.exp_le_exp]
      push_cast
      unfold J T
      linarith
    change (n:ℝ)*mass R (bands T N J) ≤ 2*(S.card:ℝ) at hc
    linarith [mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) n)]
  · rw [Real.rpow_def_of_pos hp,show log P * (-3 / 4) = -3 * log P / 4 by ring]
    exact he
end
end E257.Sieve

/- Harmonic257 -/
namespace E257.Sieve
noncomputable section
open Finset Real

def harmonic (s : Finset ℕ) := ∑ d ∈ s, (d:ℝ)⁻¹
def Down (s : Finset ℕ) : Prop := ∀ d ∈ s, 0 < d ∧ ∀ a : ℕ, a ∣ d → a ∈ s
def tau (d : ℕ) : ℝ := ↑d.divisors.card
theorem harm_nn (s : Finset ℕ) : 0 ≤ harmonic s :=
  sum_nonneg fun _ _ => by positivity

theorem down_interval (n : ℕ) : Down (Icc 1 n) := by
  intro d hd
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp hd
  exact ⟨h₁,fun a ha => mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos ha h₁,(Nat.le_of_dvd h₁ ha).trans h₂⟩⟩

theorem harmonic_lower (n : ℕ) :
    log (n+1:ℝ) ≤ harmonic (Icc 1 n) := by
  have h := sum_Ico_sub (fun n : ℕ => log n) (show 1 ≤ n+1 by omega)
  rw [Ico_add_one_right_eq_Icc,Nat.cast_add,Nat.cast_one,log_one,sub_zero] at h
  rw [← h]
  refine sum_le_sum fun i hi => ?_
  have h1 : (0:ℝ) < i := by exact_mod_cast (mem_Icc.mp hi).1
  rw [Nat.cast_add,Nat.cast_one,← log_div (by positivity) h1.ne']
  refine (log_le_sub_one_of_pos (by positivity)).trans_eq ?_
  field_simp
  ring

theorem harmonic_upper (n : ℕ) (hn : 1 ≤ n) :
    harmonic (Icc 1 n) ≤ 1 + log n := by
  induction n,hn using Nat.le_induction with
  | base => simp [harmonic]
  | succ n hn ih =>
    have hp : (0:ℝ) < n := by exact_mod_cast hn
    have h := log_le_sub_one_of_pos (div_pos hp (show 0 < (n:ℝ)+1 by positivity))
    rw [log_div hp.ne' (by positivity)] at h
    have hh : (n:ℝ)/(n+1)-1 = -(n+1:ℝ)⁻¹ := by field_simp; ring
    rw [hh] at h
    unfold harmonic at *
    rw [sum_Icc_succ_top (by omega) _,Nat.cast_add,Nat.cast_one]
    linarith

theorem harmonic_floor_lower (x : ℝ) (hx : 0 < x) :
    log x ≤ harmonic (Icc 1 ⌊x⌋₊) :=
  (log_le_log hx (Nat.lt_floor_add_one x).le).trans (harmonic_lower _)
theorem harmonic_floor_upper (x : ℝ) (hx : 1 ≤ x) :
    harmonic (Icc 1 ⌊x⌋₊) ≤ 1+log x := by
  have hn := Nat.floor_pos.mpr hx
  exact (harmonic_upper _ hn).trans (add_le_add_right (log_le_log
    (by exact_mod_cast hn) (Nat.floor_le (zero_le_one.trans hx))) _)

theorem two_le_tau {d : ℕ} (hd : 0 < d) :
    (2:ℝ)^d.primeFactors.card ≤ tau d := by
  have ht : 2^d.primeFactors.card ≤ d.divisors.card := by
    rw [Nat.card_divisors hd.ne',← prod_const]
    apply Finset.prod_le_prod
    intro p h
    obtain ⟨hp,hpd,_⟩ := Nat.mem_primeFactors.mp h
    exact Nat.succ_le_succ (hp.factorization_pos_of_dvd hd.ne' hpd)
  unfold tau
  exact_mod_cast ht

theorem tau_le_self (n : ℕ) : tau n ≤ n :=
  Nat.cast_le.mpr (Nat.card_divisors_le_self n)

theorem tau_ge_one {n : ℕ} (hn : 0 < n) : 1 ≤ tau n := by
  have h : 1 ≤ n.divisors.card := card_pos.mpr ⟨1,Nat.one_mem_divisors.mpr hn.ne'⟩
  unfold tau; exact_mod_cast h

theorem divisor_weight {s : Finset ℕ} (hs : Down s) :
    ∑ d ∈ s, (2:ℝ)^d.primeFactors.card / d ≤ (harmonic s)^2 := by
  let f : ℕ × ℕ → ℝ := fun z => (z.1:ℝ)⁻¹ * (z.2:ℝ)⁻¹
  have hsub : (s.biUnion (fun d => d.divisorsAntidiagonal)) ⊆ s ×ˢ s := by
    intro z hz
    obtain ⟨d,hd,hz⟩ := mem_biUnion.mp hz
    have he := (Nat.mem_divisorsAntidiagonal.mp hz).1
    exact mem_product.mpr ⟨(hs d hd).2 z.1 ⟨z.2,he.symm⟩,
      (hs d hd).2 z.2 ⟨z.1,he.symm.trans (mul_comm _ _)⟩⟩
  have hdis : (s : Set ℕ).PairwiseDisjoint (fun d => d.divisorsAntidiagonal) := by
    intro d _ e _ hde
    exact disjoint_left.mpr fun z hz he => hde
      ((Nat.mem_divisorsAntidiagonal.mp hz).1.symm.trans (Nat.mem_divisorsAntidiagonal.mp he).1)
  have hb : ∑ z ∈ s ×ˢ s, f z = (harmonic s)^2 := by
    simp only [f,sum_product,harmonic,sq,sum_mul,mul_sum]
    exact sum_comm
  rw [← hb]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by unfold f; positivity))
  rw [sum_biUnion hdis]
  refine sum_le_sum fun d hd => ?_
  have hh : tau d ≤ (d.divisorsAntidiagonal.card:ℝ) := by
    unfold tau
    rw [← Nat.image_fst_divisorsAntidiagonal]
    exact Nat.cast_le.mpr card_image_le
  have he : ∑ z ∈ d.divisorsAntidiagonal, f z =
      (d.divisorsAntidiagonal.card:ℝ) * (d:ℝ)⁻¹ := by
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_congr rfl fun z hz => ?_
    have ht := (Nat.mem_divisorsAntidiagonal.mp hz).1
    simp only [f,← mul_inv,← Nat.cast_mul,ht]
  rw [he,div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right ((two_le_tau (hs d hd).1).trans hh) (by positivity)

theorem harmonic_mul {s t : Finset ℕ} (hc : ∀ d ∈ s, ∀ a ∈ t, Nat.Coprime d a)
    (hd : ∀ d ∈ s, 0 < d) (ht : ∀ a ∈ t, 0 < a)
    {n : ℕ} (hn : ∀ d ∈ s, ∀ a ∈ t, d*a ≤ n) :
    harmonic s * harmonic t ≤ harmonic (Icc 1 n) := by
  let f : ℕ × ℕ → ℕ := fun z => z.1*z.2
  have hsub : (s ×ˢ t).image f ⊆ Icc 1 n := by
    intro z hz
    obtain ⟨⟨d,a⟩,hhz,rfl⟩ := mem_image.mp hz
    obtain ⟨h1,h2⟩ := mem_product.mp hhz
    exact mem_Icc.mpr ⟨Nat.mul_pos (hd d h1) (ht a h2),hn d h1 a h2⟩
  have hj : Set.InjOn f ↑(s ×ˢ t) := by
    rintro ⟨d,a⟩ h₁ ⟨e,b⟩ h₂ he
    obtain ⟨hd₁,ha⟩ := mem_product.mp h₁
    obtain ⟨he₁,hb⟩ := mem_product.mp h₂
    change d*a = e*b at he
    have hde := (hc d hd₁ b hb).dvd_of_dvd_mul_right (show d ∣ e*b from ⟨a,he.symm⟩)
    have hed := (hc e he₁ a ha).dvd_of_dvd_mul_right (show e ∣ d*a from ⟨b,he⟩)
    obtain rfl := Nat.dvd_antisymm hde hed
    rw [Nat.eq_of_mul_eq_mul_left (hd d hd₁) he]
  unfold harmonic
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
  rw [sum_image hj,sum_product]
  simp only [f,Nat.cast_mul,mul_inv,sum_mul,mul_sum]
  exact le_of_eq sum_comm
end
end E257.Sieve

/- RoughWeight257 -/
namespace E257.Sieve
noncomputable section
open Finset Real
open scoped Classical
variable {s t : Finset ℕ} {p B g : ℕ}

def strip (s t : Finset ℕ) := s.filter fun d => ∀ p ∈ t, ¬p ∣ d

theorem strip_down (hs : Down s) (t : Finset ℕ) : Down (strip s t) := by
  intro d hd
  obtain ⟨h,ht⟩ := mem_filter.mp hd
  exact ⟨(hs d h).1,fun a ha => mem_filter.mpr ⟨(hs d h).2 _ ha,
    fun p hp hpa => ht p hp (hpa.trans ha)⟩⟩

theorem strip_one (hs : Down s) (hp : 2 ≤ p) :
    ((p:ℝ)-1)*harmonic s ≤ p * harmonic (s.filter fun d => ¬ p ∣ d) := by
  let r := s.filter (fun d => p ∣ d)
  have hp' : (0:ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hj : Set.InjOn (fun d => d/p) ↑r := by
    intro a ha b hb he
    have ha' := Nat.mul_div_cancel' (mem_filter.mp ha).2
    have hb' := Nat.mul_div_cancel' (mem_filter.mp hb).2
    exact ha'.symm.trans ((congrArg (p*·) he).trans hb')
  have hsub : r.image (· / p) ⊆ s := by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := mem_image.mp hx
    obtain ⟨h1,h2⟩ := mem_filter.mp hd
    exact (hs d h1).2 _ (Nat.div_dvd_of_dvd h2)
  have hpart : (p:ℝ) * harmonic r ≤ harmonic s := by
    unfold harmonic
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity))
    rw [sum_image hj,mul_sum]
    refine sum_le_sum fun d hd => ?_
    have he := Nat.mul_div_cancel' (mem_filter.mp hd).2
    have hc : (d:ℝ) = (p:ℝ)*↑(d/p) := by exact_mod_cast he.symm
    nth_rw 1 [hc]
    rw [mul_inv,← mul_assoc,mul_inv_cancel₀ hp'.ne',one_mul]
  have htotal : harmonic r + harmonic (s.filter fun d => ¬p ∣ d) = harmonic s :=
    sum_filter_add_sum_filter_not s (fun d => p ∣ d) _
  rw [← htotal] at hpart ⊢
  linarith

theorem strip_initial (hs : Down s) (hb : 1 ≤ B) :
    harmonic s ≤ B * harmonic (strip s (Icc 2 B)) := by
  induction B,hb using Nat.le_induction with
  | base => simp [strip]
  | succ B hb ih =>
    have h : strip s (Icc 2 (B+1)) =
        (strip s (Icc 2 B)).filter fun d => ¬ (B+1) ∣ d := by
      ext d
      have he : Icc 2 (B+1) = insert (B+1) (Icc 2 B) := by
        ext z; simp only [mem_Icc,mem_insert]; omega
      simp [strip,he,and_comm,and_left_comm]
    rw [h]
    apply ih.trans
    simpa using strip_one (strip_down hs (Icc 2 B)) (p:=B+1) (by omega)

theorem strip_primes (hs : Down s) (ht : ∀ p ∈ t, p.Prime) :
    harmonic s ≤ 2^t.card * harmonic (strip s t) := by
  induction t using Finset.induction_on with
  | empty => simp [strip]
  | @insert p t hp ih =>
    have hpr := ht p (mem_insert_self _ _)
    have hd := strip_one (strip_down hs t) hpr.two_le
    have hh : strip s (insert p t) = (strip s t).filter (fun d => ¬ p ∣ d) := by
      ext d; simp [strip,and_comm,and_left_comm]
    rw [hh,card_insert_of_notMem hp,pow_succ,mul_assoc]
    apply (ih (fun i hi => ht i (mem_insert_of_mem hi))).trans
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have h1 : (2:ℝ) ≤ p := by exact_mod_cast hpr.two_le
    have h2 := harm_nn ((strip s t).filter (fun d => ¬p ∣ d))
    apply le_of_mul_le_mul_left _ (show 0 < (p:ℝ)-1 by linarith)
    nlinarith

/-- Direct replacement for the analytic Euler product estimate. The allowed
    small primes are removed by division. The remaining reciprocal sum is
    bounded by multiplying by every integer up to the sieve cutoff. -/
theorem rough_weight {z Y : ℝ} (hs : Down s) (hb : 1 ≤ B) (hg : 0 < g)
    (hy : 1 ≤ Y) (hz : 1 < z) (hsize : ∀ d ∈ s, (d:ℝ) ≤ Y)
    (hex : ∀ d ∈ s, ∀ p : ℕ, p.Prime → p ∣ d → B < p → (p:ℝ) ≤ z → p ∣ g) :
    harmonic s ≤ B * tau g * ((1 + log Y + log z)/log z) := by
  let st := strip s (Icc 2 B)
  let t := strip st g.primeFactors
  have hst := strip_down hs (Icc 2 B)
  have ht : Down t := strip_down hst _
  have hsub : t ⊆ s := by
    intro x hx; exact (mem_filter.mp (mem_filter.mp hx).1).1
  have hc : ∀ d ∈ t, ∀ a ∈ Icc 1 ⌊z⌋₊, Nat.Coprime d a := by
    intro d hd a ha
    by_contra hn
    obtain ⟨p,hp,hpd,hpa⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have h1 := (mem_filter.mp hd).2
    have h2 := (mem_filter.mp (mem_filter.mp hd).1).2
    have hp' : B < p := lt_of_not_ge fun h => h2 p (mem_Icc.mpr ⟨hp.two_le,h⟩) hpd
    have h3 : (p:ℝ) ≤ z := (Nat.cast_le.mpr ((Nat.le_of_dvd (mem_Icc.mp ha).1 hpa).trans
      (mem_Icc.mp ha).2)).trans (Nat.floor_le (zero_le_one.trans hz.le))
    have hpg := hex _ (hsub hd) p hp hpd hp' h3
    exact h1 p (Nat.mem_primeFactors.mpr ⟨hp,hpg,hg.ne'⟩) hpd
  have hpos := zero_lt_one.trans_le hy
  have hpos' := zero_lt_one.trans hz
  have hyz := one_le_mul_of_one_le_of_one_le hy hz.le
  have aux : harmonic t ≤ (1 + log Y + log z)/log z := by
    apply (le_div_iff₀ (log_pos hz)).mpr
    refine le_trans (mul_le_mul_of_nonneg_left (harmonic_floor_lower _ hpos') (harm_nn _)) ?_
    rw [add_assoc,← log_mul hpos.ne' hpos'.ne']
    refine le_trans ?_ (harmonic_floor_upper _ hyz)
    refine harmonic_mul hc (fun d hd => (ht d hd).1) (fun _ ha => (mem_Icc.mp ha).1) ?_
    intro d hd a ha
    apply Nat.le_floor
    rw [Nat.cast_mul]
    exact mul_le_mul (hsize _ (hsub hd))
      ((Nat.cast_le.mpr (mem_Icc.mp ha).2).trans (Nat.floor_le hpos'.le))
      (by positivity) hpos.le
  rw [mul_assoc]
  refine (strip_initial hs hb).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  refine (strip_primes hst (t:=g.primeFactors)
    (fun p hp => Nat.prime_of_mem_primeFactors hp)).trans ?_
  exact mul_le_mul (two_le_tau hg) aux (harm_nn _) (zero_le_one.trans (tau_ge_one hg))
end
end E257.Sieve

/- AffineMean257 -/
namespace E257.Sieve
open Real Finset
open scoped Classical
noncomputable section

def val (a W x : ℕ) := a + W*x
def quotient (a W x : ℕ) := val a W x / Nat.gcd a W

def possible (S : Finset ℕ) (y : ℕ → ℕ) (Y : ℝ) :=
  (Icc 1 ⌊Y⌋₊).filter fun d => ∃ x ∈ S, d ∣ y x

variable {a W m n : ℕ} {S : Finset ℕ} {Y err : ℝ} {y : ℕ → ℕ}

theorem in_possible (d : ℕ) :
    d ∈ possible S y Y ↔ (1 ≤ d ∧ d ≤ ⌊Y⌋₊) ∧ ∃ x ∈ S, d ∣ y x := by
  simp only [possible,mem_filter,mem_Icc]

theorem possible_down (S : Finset ℕ) (y : ℕ → ℕ) (Y : ℝ) : Down (possible S y Y) := by
  intro d hd
  obtain ⟨h1,x,hx,h2⟩ := (in_possible _).mp hd
  refine ⟨h1.1,fun k hk => (in_possible _).mpr ⟨?_,x,hx,hk.trans h2⟩⟩
  exact ⟨Nat.pos_of_dvd_of_pos hk h1.1,(Nat.le_of_dvd h1.1 hk).trans h1.2⟩

theorem val_factor (a W x : ℕ) : val a W x = Nat.gcd a W * quotient a W x := by
  unfold quotient val
  exact (Nat.mul_div_cancel' (dvd_add (Nat.gcd_dvd_left a W)
    ((Nat.gcd_dvd_right a W).trans (dvd_mul_right _ _)))).symm

theorem quotient_eq (hw : 0 < W) (a x : ℕ) :
    quotient a W x = a / Nat.gcd a W + W / Nat.gcd a W * x := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.gcd_pos_of_pos_right a hw)
  rw [← val_factor, mul_add,← mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _),
    Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
  rfl

theorem quotient_coprime (hw : 0 < W) (a x : ℕ) :
    (quotient a W x).Coprime (W/Nat.gcd a W) := by
  rw [quotient_eq hw,mul_comm (W/_),Nat.coprime_add_mul_right_left]
  exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right a hw)

theorem same_class (hw : 0 < W) {x z : ℕ} (hx : m ∣ quotient a W x)
    (hz : m ∣ quotient a W z) : x ≡ z [MOD m] := by
  have hc := (quotient_coprime hw a x).of_dvd_left hx
  have hh := (Nat.modEq_zero_iff_dvd.mpr hx).trans (Nat.modEq_zero_iff_dvd.mpr hz).symm
  rw [quotient_eq hw,quotient_eq hw] at hh
  exact Nat.ModEq.cancel_left_of_coprime hc.gcd_eq_one (Nat.ModEq.add_left_cancel' _ hh)

theorem Residues.dvd (hc : Residues S err) (he : 0 ≤ err)
    (hw : 0 < W) (a : ℕ) (hm : 0 < m) :
    ((S.filter (fun x => m ∣ quotient a W x)).card:ℝ) ≤
      (4*(2:ℝ)^m.primeFactors.card / m + err)*S.card := by
  by_cases h : ∃ x ∈ S, m ∣ quotient a W x
  · obtain ⟨z,_,hz⟩ := h
    refine le_trans ?_ (hc.estimate m z hm)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,same_class hw (mem_filter.mp hx).2 hz⟩
  · have heq : S.filter (fun x => m ∣ quotient a W x) = ∅ := by
      apply eq_empty_of_forall_notMem
      exact fun x hx => h ⟨x,mem_filter.mp hx⟩
    rw [heq,card_empty,Nat.cast_zero]
    positivity

theorem pair_divisors (hn : 0 < n) (hy : 0 ≤ Y) (hs : (n:ℝ) ≤ Y^2) :
    tau n ≤ 2 * ((n.divisors.filter (fun d => d ≤ ⌊Y⌋₊)).card:ℝ) := by
  have h := card_filter_add_card_filter_not (s:=n.divisors) (fun d => d ≤ ⌊Y⌋₊)
  suffices hm : (n.divisors.filter (fun d => ¬d ≤ ⌊Y⌋₊)).card ≤
      (n.divisors.filter (fun d => d ≤ ⌊Y⌋₊)).card by
    unfold tau; exact_mod_cast (show n.divisors.card ≤
      2*(n.divisors.filter (fun d => d ≤ ⌊Y⌋₊)).card by omega)
  apply card_le_card_of_injOn (fun d => n/d)
  · intro d hd
    obtain ⟨h1,h2⟩ := mem_filter.mp hd
    have hd' := Nat.dvd_of_mem_divisors h1
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hd',hn.ne'⟩,?_⟩
    have h3 : Y < (d:ℝ) := lt_of_not_ge fun h => h2 (Nat.le_floor h)
    have h4 : (↑(n/d):ℝ)*d = n := by exact_mod_cast Nat.div_mul_cancel hd'
    apply Nat.le_floor
    by_contra! ht
    nlinarith
  · intro d hd e he hde
    have h1 := Nat.div_div_self (Nat.dvd_of_mem_divisors (mem_filter.mp hd).1) hn.ne'
    have h2 := Nat.div_div_self (Nat.dvd_of_mem_divisors (mem_filter.mp he).1) hn.ne'
    exact h1.symm.trans ((congrArg (n / ·) hde).trans h2)

theorem count_pair (h : ∀ x ∈ S, 0 < y x ∧ (y x:ℝ) ≤ Y^2) (hy : 0 ≤ Y) :
    ∑ x ∈ S, tau (y x) ≤ 2 * ∑ d ∈ possible S y Y,
      ((S.filter fun x => d ∣ y x).card:ℝ) := by
  simp_rw [← sum_boole]
  rw [sum_comm (s:=possible S y Y),mul_sum]
  refine sum_le_sum fun x hx => ?_
  refine (pair_divisors (h x hx).1 hy (h x hx).2).trans ?_
  rw [sum_boole]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro d hd
  obtain ⟨h₁,h₂⟩ := mem_filter.mp hd
  have h3 := Nat.dvd_of_mem_divisors h₁
  exact mem_filter.mpr ⟨(in_possible d).mpr
    ⟨⟨Nat.pos_of_dvd_of_pos h3 (h x hx).1,h₂⟩,x,hx,h3⟩,h3⟩

theorem Residues.mean (hc : Residues S err) (he : 0 ≤ err) (hw : 0 < W)
    (h : ∀ x ∈ S, 0 < quotient a W x ∧ (quotient a W x:ℝ) ≤ Y^2) (hy : 0 ≤ Y) :
    ∑ x ∈ S, tau (quotient a W x) ≤
      (8 * (harmonic (possible S (quotient a W) Y))^2 + 2*Y*err) * S.card := by
  let s := possible S (quotient a W) Y
  have hs := possible_down S (quotient a W) Y
  have hcard : (s.card:ℝ) ≤ Y := by
    have hb := card_le_card (show s ⊆ Icc 1 ⌊Y⌋₊ from filter_subset _ _)
    rw [Nat.card_Icc,Nat.add_sub_cancel] at hb
    exact (Nat.cast_le.mpr hb).trans (Nat.floor_le hy)
  refine (count_pair h hy).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left (sum_le_sum (s:=s)
    (fun d hd => hc.dvd he hw a (hs d hd).1)) (by norm_num : (0:ℝ) ≤ 2)) ?_
  rw [← sum_mul,sum_add_distrib,sum_const,nsmul_eq_mul]
  simp_rw [mul_div_assoc]
  rw [← mul_sum]
  have h1 := divisor_weight hs
  have h2 := mul_le_mul_of_nonneg_right hcard he
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  change (∑ d ∈ s, (2:ℝ)^d.primeFactors.card / d) ≤ (harmonic s)^2 at h1
  change _ ≤ (8*(harmonic s)^2+_)
  linarith

end
end E257.Sieve

/- DivisorBounds257 -/
namespace E257.Sieve
open Real Finset
noncomputable section
variable {T : ℝ} {a W N J j g : ℕ} {S : Finset ℕ}

/-- Bounds on one terminal value over the full unsieved interval. -/
def Bounded (S : Finset ℕ) (T : ℝ) (a W : ℕ) :=
  ∀ x ∈ S, 0 < val a W x ∧ (val a W x:ℝ) ≤ 3*exp T

theorem Bounded.quots (h : Bounded S T a W) :
    ∀ x ∈ S, 0 < quotient a W x ∧ (quotient a W x:ℝ) ≤ (√(3*exp T))^2 := by
  intro x hx
  obtain ⟨h0,hx'⟩ := h x hx
  have h1 : 0 < quotient a W x := by
    rw [val_factor] at h0
    exact Nat.pos_of_ne_zero (right_ne_zero_of_mul h0.ne')
  rw [sq_sqrt (by positivity)]
  exact ⟨h1, (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans hx'⟩

theorem root_bounds (ht : 1 ≤ T) :
    1 ≤ √(3*exp T) ∧ 1+log (√(3*exp T)) ≤ 4*T ∧
    √(3*exp T)*exp (-3*T/4) ≤ 2 := by
  have h1 : 1 ≤ exp T := Real.one_le_exp (zero_le_one.trans ht)
  have hy : 1 ≤ √(3*exp T) := (Real.le_sqrt (by norm_num) (by positivity)).mpr (by linarith)
  have h2 := Real.sq_sqrt (show 0 ≤ 3*exp T by positivity)
  refine ⟨hy,?_,?_⟩
  · have hh : √(3*exp T) ≤ 3*exp T := by nlinarith
    have hlog := Real.log_le_log (zero_lt_one.trans_le hy) hh
    rw [Real.log_mul (by norm_num) (exp_pos _).ne',log_exp] at hlog
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num)]
  · have hh : √(3*exp T) ≤ 2*exp (T/2) := by
      have he : exp (T/2)^2 = exp T := by
        rw [sq,← Real.exp_add,add_halves]
      nlinarith [Real.exp_pos (T/2)]
    refine (mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans ?_
    rw [mul_assoc,← Real.exp_add]
    exact mul_le_of_le_one_right (by norm_num) (Real.exp_le_one_iff.mpr (by linarith))

theorem unrestricted_mean (ht : 1 ≤ T) (hw : 0 < W)
    (h : Residues S (exp (-3*T/4))) (hs : Bounded S T a W) :
    ∑ x ∈ S, tau (quotient a W x) ≤ (132*T^2) * S.card := by
  obtain ⟨hy,hlog,he⟩ := root_bounds ht
  let s := possible S (quotient a W) (√(3*exp T))
  have hh : harmonic s ≤ 4*T := by
    refine le_trans ?_ ((harmonic_floor_upper _ hy).trans hlog)
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
  refine (h.mean (exp_pos _).le hw hs.quots (by positivity)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  change 8 * harmonic s ^ 2 + _ ≤ _
  nlinarith [pow_le_pow_left₀ (harm_nn s) hh 2]

/-- An exceptional prime of W in the primitive quotient must also divide
    the fixed gcd. -/
theorem quotient_prime (hw : 0 < W) {x p : ℕ} (hp : p.Prime) (hW : p ∣ W)
    (hd : p ∣ quotient a W x) : p ∣ Nat.gcd a W := by
  have h1 := (quotient_coprime hw a x).of_dvd_left hd
  have h2 : p ∣ Nat.gcd a W * (W/Nat.gcd a W) := by
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)]
    exact hW
  exact (hp.dvd_mul.mp h2).resolve_right (hp.coprime_iff_not_dvd.mp h1)

def Avoids (S : Finset ℕ) (a W B : ℕ) (z : ℝ) :=
  ∀ x ∈ S, ∀ p : ℕ, p.Prime → B < p → (p:ℝ) ≤ z → ¬ p ∣ W → ¬ p ∣ val a W x

theorem Avoids.allow (hs : Avoids S a W (2*N*j) (Z T N J j)) (hw : 0 < W)
    {x p : ℕ} (hx : x ∈ S) (hp : p.Prime) (hd : p ∣ quotient a W x)
    (hl : 2*N*j < p) (hu : (p:ℝ) ≤ Z T N J j) : p ∣ Nat.gcd a W := by
  by_cases hW : p ∣ W
  · exact quotient_prime hw hp hW hd
  exact (hs x hx p hp hl hu hW (hd.trans (Nat.div_dvd_of_dvd (dvd_add (Nat.gcd_dvd_left _ _)
    ((Nat.gcd_dvd_right _ _).trans (dvd_mul_right _ _)))))).elim

theorem ratio_bound (ht : 1 ≤ T) (hn : 0 < N) (hj : 0 < j) (hj' : j ≤ J) :
    (1 + log (√(3*exp T)) + log (Z T N J j)) / log (Z T N J j) ≤
      1000000*(N:ℝ)*j^4 := by
  have hc := cut_pos (zero_lt_one.trans_le ht) hn (hj.trans_le hj') hj
  unfold Z
  rw [log_exp]
  apply (div_le_iff₀ hc).mpr
  have h1 : (1:ℝ) ≤ N := by exact_mod_cast hn
  have h2 : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hd : 1 ≤ 200000 * (N:ℝ) * (j:ℝ)^4 :=
    one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ h2)
  have h0 := zero_le_one.trans ht
  rw [cut,divisor_low hj']
  have he : 1000000*(N:ℝ)*(j:ℝ)^4 * (T/(200000*N*(j:ℝ)^4)) = 5*T := by
    field_simp
    ring
  rw [he]
  linarith [(root_bounds ht).2.1,div_le_self h0 hd]

def meanBound (N j : ℕ) : ℝ := 40000000000000 * (N:ℝ)^4 * (j:ℝ)^10

/-- Both sieved estimates, with g = gcd(a,W) in general, or g = 1 when
    each quotient is coprime to W. -/
theorem sharp_mean (ht : 1 ≤ T) (hw : 0 < W) (hn : 0 < N) (hj : 0 < j) (hj' : j ≤ J)
    (h : Residues S (exp (-3*T/4))) (hs : Bounded S T a W) (hg : 0 < g)
    (hallowed : ∀ x ∈ S, ∀ p : ℕ, p.Prime → p ∣ quotient a W x → 2*N*j < p →
      (p:ℝ) ≤ Z T N J j → p ∣ g) :
    ∑ x ∈ S, tau (quotient a W x) ≤ (meanBound N j * tau g ^ 2) * S.card := by
  let Y := √(3*exp T)
  let s := possible S (quotient a W) Y
  obtain ⟨hy,_,he⟩ := root_bounds ht
  have hz : 1 < Z T N J j :=
    Real.one_lt_exp_iff.mpr (cut_pos (zero_lt_one.trans_le ht) hn (hj.trans_le hj') hj)
  have hd : Down s := possible_down _ _ _
  have hsize : ∀ d ∈ s, (d:ℝ) ≤ Y := fun d h =>
    (Nat.cast_le.mpr ((in_possible _).mp h).1.2).trans (Nat.floor_le (by unfold Y; positivity))
  have hh : harmonic s ≤ 2000000*(N:ℝ)^2*(j:ℝ)^5*tau g := by
    have hb : 1 ≤ 2*N*j := Nat.mul_pos (Nat.mul_pos (by decide) hn) hj
    refine (rough_weight hd hb hg hy hz hsize ?_).trans ?_
    · intro d hd' p hp hp' hl hu
      obtain ⟨_,x,hx,hxd⟩ := (in_possible _).mp hd'
      exact hallowed x hx p hp (hp'.trans hxd) hl hu
    · have h1 := mul_le_mul_of_nonneg_left (ratio_bound ht hn hj hj')
        (show (0:ℝ) ≤ ↑(2*N*j) * tau g by unfold tau; positivity)
      exact h1.trans_eq (by push_cast; ring)
  refine (h.mean (exp_pos _).le hw hs.quots (by positivity)).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
  change 8*harmonic s^2 + _ ≤ _
  have h1 : 1 ≤ (N:ℝ)^4 * (j:ℝ)^10 * tau g^2 := by
    refine one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le ?_ ?_)
      (one_le_pow₀ (tau_ge_one hg))
    · exact one_le_pow₀ (by exact_mod_cast hn)
    · exact one_le_pow₀ (by exact_mod_cast hj)
  unfold meanBound
  linarith [pow_le_pow_left₀ (harm_nn s) hh 2]
end
end E257.Sieve

/- ColumnRules257 -/
namespace E257.Sieve
open Finset Real
noncomputable section
variable {T : ℝ} {N J k p a W j x : ℕ}

def roots (a W p : ℕ) := (range p).filter fun r => p ∣ val a W r

theorem hit_root (h : p ∣ val a W x) (hp : 0 < p) : x%p ∈ roots a W p := by
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hp), Nat.modEq_zero_iff_dvd.mp ?_⟩
  exact (((Nat.mod_modEq x p).mul_left W).add_left a).trans (Nat.modEq_zero_iff_dvd.mpr h)

theorem roots_one (hp : Nat.Prime p) (hw : ¬ p ∣ W) (a : ℕ) :
    (roots a W p).card ≤ 1 := by
  apply card_le_one.mpr
  intro r hr t ht
  obtain ⟨hr1,hr2⟩ := mem_filter.mp hr
  obtain ⟨ht1,ht2⟩ := mem_filter.mp ht
  have he := (Nat.modEq_zero_iff_dvd.mpr hr2).trans (Nat.modEq_zero_iff_dvd.mpr ht2).symm
  have hm := Nat.ModEq.cancel_left_of_coprime (hp.coprime_iff_not_dvd.mpr hw).gcd_eq_one
    (Nat.ModEq.add_left_cancel' a he)
  simpa [Nat.ModEq,Nat.mod_eq_of_lt (mem_range.mp hr1),Nat.mod_eq_of_lt (mem_range.mp ht1)] using hm

/-- Depth j contributes N possible exclusions only when both cutoffs permit it. -/
def active (T : ℝ) (N J W p : ℕ) :=
  (Icc 1 J).filter (fun j => 2*N*j < p ∧ (p:ℝ) ≤ Z T N J j ∧ ¬p ∣ W)

def rules (T : ℝ) (N J W : ℕ) (A : Fin N → ℕ → ℕ) : Rules :=
  fun p => (active T N J W p).biUnion fun j =>
    univ.biUnion fun i => roots (A i j) W p

theorem active_size (ht : 0 < T) (hn : 0 < N) (hj : 0 < J)
    (hp : p ∈ pool T N J k) (W : ℕ) :
    (active T N J W p).card ≤ k ∧ 2*N*(active T N J W p).card ≤ p := by
  have hsub : active T N J W p ⊆ Icc 1 (min k (p/(2*N))) := by
    intro j h
    obtain ⟨h1,h2,h3,_⟩ := mem_filter.mp h
    obtain ⟨hl,_⟩ := mem_Icc.mp h1
    refine mem_Icc.mpr ⟨hl,le_min ?_ ?_⟩
    · by_contra! hgt
      have hz := Z_anti ht hn hj (Nat.succ_pos k) hgt
      exact not_lt_of_ge (h3.trans hz) (mem_pool.mp hp).2.1
    · apply (Nat.le_div_iff_mul_le (by positivity : 0 < 2*N)).mpr
      rw [mul_comm]; exact h2.le
  have hb := card_le_card hsub
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hb
  have hc := (Nat.le_div_iff_mul_le (by positivity : 0 < 2*N)).mp
    (le_min_iff.mp hb).2
  exact ⟨(le_min_iff.mp hb).1,by rw [mul_comm]; exact hc⟩

theorem rules_admissible (ht : 0 < T) (hn : 0 < N) (hj : 0 < J)
    (W : ℕ) (A : Fin N → ℕ → ℕ) : Admiss T N J (rules T N J W A) := by
  intro k _ _ p hp
  let D := active T N J W p
  obtain ⟨hc,hhalf⟩ := active_size ht hn hj hp W
  have hcard : (rules T N J W A p).card ≤ N*D.card := by
    refine card_biUnion_le.trans ?_
    have he : (∑ _j ∈ D, N) = N*D.card := by simp [mul_comm]
    rw [← he]
    refine sum_le_sum fun j hm => card_biUnion_le.trans ?_
    have hh := (mem_filter.mp hm).2.2.2
    exact (sum_le_sum (s:=univ) (fun i _ => roots_one (mem_pool.mp hp).1 hh (A i j))).trans
      (by simp)
  refine ⟨?_,(Nat.mul_le_mul_right 2 hcard).trans ?_,hcard.trans (Nat.mul_le_mul_left N hc)⟩
  · intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    obtain ⟨r,_,hr⟩ := mem_biUnion.mp hi
    exact (mem_filter.mp hr).1
  · rw [mul_comm,← mul_assoc]
    exact hhalf

def sifted (T : ℝ) (N n W : ℕ) (A : Fin N → ℕ → ℕ) :=
  survivors n (rules T N (depth T) W A) (bands T N (depth T))

theorem column_avoids (ht : 1 < T) (hn : 0 < N) (n W : ℕ)
    (A : Fin N → ℕ → ℕ) (i : Fin N) (hj : 0 < j) (hj' : j ≤ depth T) :
    Avoids (sifted T N n W A) (A i j) W (2*N*j) (Z T N (depth T) j) := by
  intro x hx p hp hl hu hw hd
  have hz := Z_anti (zero_lt_one.trans ht) hn (depth_pos ht) (show 0 < 1 by decide) hj
  have hm := covered ht hn hp (hu.trans hz)
  refine (mem_filter.mp hx).2 p hm ?_
  exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨mem_Icc.mpr ⟨hj,hj'⟩,hl,hu,hw⟩,
    mem_biUnion.mpr ⟨i,mem_univ _,hit_root hd hp.pos⟩⟩

theorem exact_prime (hp : Nat.Prime p) (hd : p ∣ quotient a W x)
    (hc : (quotient a W x).Coprime W) (hw : p ∣ Nat.gcd a W) : False :=
  hp.coprime_iff_not_dvd.mp (hc.of_dvd_left hd) (hw.trans (Nat.gcd_dvd_right _ _))
end
end E257.Sieve

/- SieveLemma257 -/
namespace E257.Sieve
open Finset Real Filter
noncomputable section
variable {T ε : ℝ} {N n j W : ℕ} {A : Fin N → ℕ → ℕ} {S : Finset ℕ}

/-- Conclusions for the very same finite subset of the offsets 0,...,n−1.
    The bound on an individual form is only needed for its divisor estimate. -/
structure Column (S : Finset ℕ) (T : ℝ) (N n W : ℕ) (A : Fin N → ℕ → ℕ) : Prop where
  sub : S ⊆ range n
  classes : Residues S (exp (-3*T/4))
  excludes : ∀ i : Fin N, ∀ j, 0 < j → j ≤ depth T →
    Avoids S (A i j) W (2*N*j) (Z T N (depth T) j)
  mean : ∀ i : Fin N, ∀ j, Bounded S T (A i j) W →
    ∑ x ∈ S, tau (quotient (A i j) W x) ≤ 132*T^2 * S.card
  short : ∀ i : Fin N, ∀ j, 0 < j → j ≤ depth T → Bounded S T (A i j) W →
    ∑ x ∈ S, tau (quotient (A i j) W x) ≤
      (meanBound N j * tau (Nat.gcd (A i j) W)^2) * S.card
  exact_short : ∀ i : Fin N, ∀ j, 0 < j → j ≤ depth T → Bounded S T (A i j) W →
    (∀ x ∈ S, Nat.Coprime (quotient (A i j) W x) W) →
    ∑ x ∈ S, tau (quotient (A i j) W x) ≤ meanBound N j * S.card

theorem column_of_classes (ht : 1 < T) (hn : 0 < N) (hw : 0 < W)
    (h : Residues (sifted T N n W A) (exp (-3*T/4))) :
    Column (sifted T N n W A) T N n W A := by
  have he (i : Fin N) (j : ℕ) := column_avoids (j:=j) ht hn n W A i
  refine ⟨filter_subset _ _,h,he,fun i j hsize => unrestricted_mean ht.le hw h hsize,?_,?_⟩
  · intro i j hj hj' hsize
    exact sharp_mean ht.le hw hn hj hj' h hsize (Nat.gcd_pos_of_pos_right (A i j) hw)
      (fun _ hx p hp hd hl hu => (he i j hj hj').allow hw hx hp hd hl hu)
  · intro i j hj hj' hsize hcop
    have hm := sharp_mean ht.le hw hn hj hj' h hsize (g:=1) (by decide)
      (fun _ hx p hp hd hl hu => (exact_prime hp hd (hcop _ hx)
        ((he i j hj hj').allow hw hx hp hd hl hu)).elim)
    simpa [tau] using hm

/-- Direct finite form for the later construction, in log scale T. -/
theorem make_column (ht : 1 < T) (hn : 0 < N) (hw : 0 < W) (hroom : Room T N (depth T))
    (hlen : exp (98*T/100) ≤ n) (A : Fin N → ℕ → ℕ) :
    Column (sifted T N n W A) T N n W A :=
  column_of_classes ht hn hw <| (residue_sieve
    (rules_admissible (zero_lt_one.trans ht) hn (depth_pos ht) W A)
    hn (depth_pos ht) hroom hlen).2

/-- The uniform simultaneous sieve and divisor estimates for growing N.
    Translate the left endpoint into A. No primitivity assumption is made
    on A or W. The constant in meanBound is absolute. -/
theorem uniform_column (hε : 0 < ε) :
    ∀ᶠ P : ℝ in atTop, ∀ (N n W : ℕ) (A : Fin N → ℕ → ℕ),
      0 < N → (N:ℝ) ≤ (log P)^((1:ℝ)/10) → P^((98:ℝ)/100) ≤ (n:ℝ) → 0 < W →
      ∃ S : Finset ℕ, (n:ℝ)*P^(-ε) ≤ S.card ∧ Column S (log P) N n W A := by
  filter_upwards [uniform_sieve hε,tendsto_log_atTop.eventually (eventually_gt_atTop 1),
    eventually_gt_atTop (0:ℝ)] with P h ht hP
  intro N n W A hn hN hlen hw
  obtain ⟨hs,he⟩ := h N n _ hn hN hlen (rules_admissible
    (zero_lt_one.trans ht) hn (depth_pos ht) W A)
  rw [Real.rpow_def_of_pos hP,show log P * (-3 / 4) = -3 * log P / 4 by ring] at he
  exact ⟨_,hs,column_of_classes ht hn hw he⟩

/-- Specialization for choosing the common offset of a whole row of labels.
    The positive values of A i 1 are the labels at the first possible offset.
    The sizes of the labels themselves are unrestricted. -/
theorem rough_labels (ht : 1 < T) (hn : 0 < N) (hw : 0 < W)
    (hroom : Room T N (depth T)) (hlen : exp (98*T/100) ≤ n)
    (hsmall : ∀ p : ℕ, p.Prime → p ≤ 2*N → p ∣ W) (u : Fin N → ℕ)
    (hcop : ∀ i, (u i).Coprime W) :
    ∃ x < n, ∀ i : Fin N, ∀ p : ℕ, p.Prime → p ∣ u i + W*x →
      exp (T/(200000*N)) < p := by
  let A : Fin N → ℕ → ℕ := fun i _ => u i
  have h := make_column ht hn hw hroom hlen A
  obtain ⟨x,hx⟩ := h.classes.nonempty
  refine ⟨x,mem_range.mp (h.sub hx),?_⟩
  intro i p hp hpd
  have hc : (u i + W*x).Coprime W := by
    rw [mul_comm W,Nat.coprime_add_mul_right_left]
    exact hcop i
  have hW := hp.coprime_iff_not_dvd.mp (hc.of_dvd_left hpd)
  have hlarge : 2*N*1 < p := by
    rw [mul_one]; exact lt_of_not_ge fun hle => hW (hsmall p hp hle)
  by_contra! hle
  have hcut : (p:ℝ) ≤ Z T N (depth T) 1 := by
    simpa [Z,cut,divisor_low (show 1 ≤ depth T from depth_pos ht)] using hle
  exact h.excludes i 1 (by decide) (depth_pos ht) x hx p hp hlarge hcut hW hpd
end
end E257.Sieve
