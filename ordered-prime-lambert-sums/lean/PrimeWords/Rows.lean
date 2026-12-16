module
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Order
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section
namespace PrimeWords
open Finset

/-- Equal-projection fibers cancel precisely when their signed sums against all
integer-valued tests vanish. A singleton indicator isolates any chosen fiber. -/
def rows (H L : ℤ) (n : ℕ) (P : ℤ → Prop) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (u v s : ι → ℤ),
    Fintype.card ι = n ∧ Function.Injective u ∧
    (∀ i, 0 ≤ u i ∧ 0 ≤ v i ∧ v i ≤ L*u i ∧ (s i = 1 ∨ s i = -1)) ∧
    (∃ i, u i = 0 ∧ v i = 0 ∧ s i = 1) ∧
    (∀ k, P k → ∀ f : ℤ → ℤ, (∑ i, s i * f (k*u i - v i)) = 0) ∧
    (∀ k, L < k → k ≤ H → Function.Injective (fun i => k*u i - v i))

def x (i : Fin 6) : ℤ := if i.val ≤ 2 then i.val else (i.val:ℤ)+1
def y (i : Fin 6) : ℤ := match i with
  | 0 => 0 | 1 => 4 | 2 => 2 | 3 => 10 | 4 => 8 | 5 => 12
def sign (i : Fin 6) : ℤ := if i.val = 0 ∨ i.val = 3 ∨ i.val = 4 then 1 else -1

-- proofs
private theorem unpair {ι κ : Type} {a : ι → ℤ} {b : κ → ℤ} {C : ℤ}
    (hc : 0 < C) (ha : Function.Injective a) (hb : Function.Injective b)
    (bound : ∀ i, 0 ≤ a i ∧ a i < C) :
    Function.Injective (fun p : ι × κ => a p.1 + C*b p.2) := by
  rintro ⟨i,j⟩ ⟨k,l⟩ e
  change a i + C*b j = a k + C*b l at e
  have he := congrArg (fun z => z % C) e
  simp only [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (bound i).1 (bound i).2,
    Int.emod_eq_of_lt (bound k).1 (bound k).2] at he
  obtain rfl := ha he
  exact Prod.ext rfl (hb (mul_left_cancel₀ hc.ne' (add_left_cancel e)))

theorem combine {H A L : ℤ} (ha : A ≤ L) {m n : ℕ} {P Q R : ℤ → Prop}
    (p : rows H A m P) (q : rows H L n Q) (r : ∀ k, R k → P k ∨ Q k) :
    rows H L (m*n) R := by
  obtain ⟨I,hI,u,v,s,ci,iu,b,⟨i,ui,vi,si⟩,e,t⟩ := p
  obtain ⟨J,hJ,w,z,a,cj,iw,d,⟨j,wj,zj,aj⟩,f,g⟩ := q
  let C := 1 + ∑ i, (1+|H|)*u i
  have nn (l : I) : 0 ≤ (1+|H|)*u l :=
    mul_nonneg (by linarith [abs_nonneg H]) (b l).1
  have hc : 0 < C := by unfold C; linarith [sum_nonneg (s:=univ) (fun l _ => nn l)]
  have big (l : I) : (1+|H|)*u l < C := by
    unfold C
    linarith [single_le_sum (f:=fun o => (1+|H|)*u o) (fun o _ => nn o) (mem_univ l)]
  refine ⟨I × J,inferInstance,fun p => u p.1+C*w p.2,fun p => v p.1+C*z p.2,
    fun p => s p.1*a p.2, by rw [Fintype.card_prod,ci,cj],unpair hc iu iw ?_,?_,
    ⟨(i,j),by simp [ui,wj],by simp [vi,zj],by simp [si,aj]⟩,?_,?_⟩
  · intro l
    exact ⟨(b l).1,by nlinarith [big l,mul_nonneg (abs_nonneg H) (b l).1]⟩
  · rintro ⟨l,o⟩
    obtain ⟨h₁,h₂,h₃,h₄⟩ := b l
    obtain ⟨h₅,h₆,h₇,h₈⟩ := d o
    refine ⟨add_nonneg h₁ (mul_nonneg hc.le h₅),add_nonneg h₂ (mul_nonneg hc.le h₆),?_,?_⟩
    · dsimp; nlinarith [mul_le_mul_of_nonneg_left h₇ hc.le]
    · dsimp; rcases h₄ with h|h <;> rcases h₈ with h'|h' <;> simp [h,h']
  · intro k hk F
    rw [Fintype.sum_prod_type]
    rcases r k hk with h|h
    · rw [sum_comm]
      apply sum_eq_zero
      intro o _
      convert e k h (fun x => a o * F (x+C*(k*w o-z o))) using 1
      apply sum_congr rfl
      intro l _
      dsimp
      ring_nf
    · apply sum_eq_zero
      intro l _
      convert f k h (fun x => s l * F (k*u l-v l+C*x)) using 1
      apply sum_congr rfl
      intro o _
      dsimp
      ring_nf
  · intro k hk hH
    have bnd (l : I) : 0 ≤ k*u l-v l ∧ k*u l-v l < C := by
      obtain ⟨hu,hv,hv',_⟩ := b l
      constructor
      · nlinarith [mul_le_mul_of_nonneg_right (ha.trans hk.le) hu]
      · nlinarith [big l,mul_le_mul_of_nonneg_right (hH.trans (le_abs_self H)) hu]
    convert unpair hc (t k (ha.trans_lt hk) hH) (g k hk hH) bnd using 1
    funext p
    dsimp
    ring

private theorem cancel (k : ℤ) (h : k = 1 ∨ k = 2 ∨ k = 4) (F : ℤ → ℤ) :
    (∑ i, sign i * F (k*x i - y i)) = 0 := by
  rcases h with rfl|rfl|rfl <;>
    norm_num [Fin.sum_univ_succ,sign,x,y]
  ring

theorem six (H t : ℤ) (ht : 0 ≤ t) :
    rows H (t+4) 6 (fun k => k-t=1 ∨ k-t=2 ∨ k-t=4) := by
  refine ⟨Fin 6,inferInstance,x,fun i => t*x i+y i,sign,by simp,?_,?_,
    ⟨0,by decide,by norm_num [x,y],by decide⟩,?_,?_⟩
  · intro i j
    unfold x
    split_ifs <;> omega
  · intro i
    fin_cases i <;> norm_num [x,y,sign] <;> omega
  · intro k hk F
    convert cancel (k-t) hk F using 1
    apply sum_congr rfl
    intro i _
    dsimp; ring_nf
  · intro k hk _ i j
    fin_cases i <;> fin_cases j <;> norm_num [x,y] <;> omega

private theorem twoRows (H t : ℤ) (ht : 0 ≤ t) :
    rows H (t+4) 2 (fun k => k = t+3) := by
  refine ⟨Bool,inferInstance,fun b => if b then 1 else 0,fun b => if b then t+3 else 0,
    fun b => if b then -1 else 1,by simp,?_,?_,⟨false,rfl,rfl,rfl⟩,?_,?_⟩
  · intro i j; cases i <;> cases j <;> simp
  · intro i; cases i <;> simp ; omega
  · intro k hk f
    subst k
    simp
  · intro k hk _ i j
    cases i <;> cases j <;> simp <;> omega

theorem twelve (H t : ℤ) (ht : 0 ≤ t) :
    rows H (t+4) 12 (fun k => t < k ∧ k ≤ t+4) := by
  exact combine le_rfl (six H t ht) (twoRows H t ht) (by intro k h; omega)

/-- The compressed construction for every number of blocks. The depth cap
can be any integer, including the paper's choice H = (D+3)4g. -/
theorem compressed (g : ℕ) (H : ℤ) :
    rows H (4*g) (12^g) (fun k => 1 ≤ k ∧ k ≤ 4*g) := by
  induction g with
  | zero =>
    simp only [Nat.cast_zero,mul_zero,pow_zero]
    refine ⟨Unit,inferInstance,fun _ => 0,fun _ => 0,fun _ => 1,by simp,
      fun _ _ _ => Subsingleton.elim _ _,by simp,⟨(),rfl,rfl,rfl⟩,?_,
      fun _ _ _ _ _ _ => Subsingleton.elim _ _⟩
    intro k h
    omega
  | succ g ih =>
    rw [pow_succ, Nat.cast_succ, mul_add, mul_one]
    exact combine (by omega) ih (twelve H (4*g) (by omega)) (by intro k h; omega)

/-- Inclusion-exclusion for marked groups. Here I indexes the groups omitted.
The weight can depend on the entire exponent vector, so repeated colors are allowed. -/
theorem isolate (d t : ℕ) (E : Finset (Fin d → ℕ)) (w : (Fin d → ℕ) → ℤ)
    (all : (fun _ => 1) ∈ E) (deg : ∀ e ∈ E, ∑ i, e i ≤ d) :
    (∑ I ∈ (univ : Finset (Fin d)).powerset, (-1:ℤ)^I.card *
      ∑ e ∈ E, w e * ∏ i, (Nat.choose (if i ∈ I then 0 else t) (e i) : ℤ)) =
    w (fun _ => 1)*(t:ℤ)^d := by
  simp only [mul_sum]
  rw [sum_comm]
  rw [sum_eq_single_of_mem (fun _ => 1) all]
  · rw [sum_eq_single_of_mem ∅ (mem_powerset.mpr (empty_subset _))]
    · simp
    intro I _ h
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr h
    rw [prod_eq_zero (mem_univ i) (by simp [hi]),mul_zero,mul_zero]
  intro e he hne
  let Z := univ.filter fun i => e i = 0
  have hz : Z.Nonempty := by
    by_contra hn
    have hp (i) : 1 ≤ e i := Nat.one_le_iff_ne_zero.mpr
      (fun h => hn ⟨i,mem_filter.mpr ⟨mem_univ i,h⟩⟩)
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hne
    have hlt := sum_lt_sum (s:=univ) (f:=fun _ => 1) (g:=e)
      (fun i _ => hp i) ⟨i,mem_univ _,lt_of_le_of_ne (hp i) (Ne.symm hi)⟩
    exact (deg e he).not_gt (by simpa using hlt)
  have small : Z.powerset ⊆ (univ : Finset (Fin d)).powerset :=
    fun _ _ => mem_powerset.mpr (subset_univ _)
  rw [← sum_subset small]
  · have eq (I : Finset (Fin d)) (h : I ∈ Z.powerset) (i : Fin d) :
        Nat.choose (if i ∈ I then 0 else t) (e i) = Nat.choose t (e i) := by
      by_cases hi : i ∈ I
      · simp [(mem_filter.mp ((mem_powerset.mp h) hi)).2]
      simp [hi]
    calc
      _ = ∑ I ∈ Z.powerset, (-1:ℤ)^I.card * (w e * ∏ i, (Nat.choose t (e i) : ℤ)) := by
        apply sum_congr rfl
        intro I h
        simp_rw [eq I h]
      _ = 0 := by rw [← sum_mul,sum_powerset_neg_one_pow_card_of_nonempty hz,zero_mul]
  intro I _ h
  obtain ⟨i,hi,hz'⟩ := not_subset.mp (mt mem_powerset.mpr h)
  have hi' : e i ≠ 0 := fun h => hz' (mem_filter.mpr ⟨mem_univ i,h⟩)
  rw [prod_eq_zero (mem_univ i) (by simp [hi,Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hi')]),
    mul_zero,mul_zero]

end PrimeWords
