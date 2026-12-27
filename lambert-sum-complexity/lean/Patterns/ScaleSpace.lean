module
public import Patterns.Game
public import Patterns.Pick

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

namespace Signal
open E257 Sieve Pool Real
open scoped Classical
variable {A : Set ℕ} {a b n t D Z k P H L K : ℕ}
open CRT Prism
variable {s l M W₀ r₀ X j y Q : ℕ}
variable {B : Bundle K H s l M Z W₀ r₀ (s/2)} {σ : B.Idx → Bool}
variable {g : Game A a t L X B σ} {z : ℕ} {T : ℝ}

def rows (B : Bundle K H s l M Z W₀ r₀ (s/2)) := 2*Fintype.card B.Idx

lemma positive (B : Bundle K H s l M Z W₀ r₀ (s/2)) : 0 < rows B :=
  Nat.mul_pos (by decide) B.pos

def edge (N H : ℕ) := 1/(200000*(N:ℝ)*H^4)

structure Space (g : Game A a t L X B σ) (T : ℝ) : Prop where
  high : 1 < T
  room : Sieve.Room T (rows B) (Sieve.depth T)
  deep : 2*H ≤ Sieve.depth T
  large : 100 ≤ exp T
  root : (H:ℝ) ≤ √(exp T)
  modulus : 2*(B.W:ℝ) ≤ √(exp T)
  shifts : (tall B.h H:ℝ) ≤ √(exp T)
  width : 3*g.W*exp (98*T/100) ≤ exp T
  far : (X:ℝ) ≤ exp (edge (rows B) H*T)
  cost : ((Fintype.card B.Idx*H:ℕ):ℝ) * badCost ∅ (exp (edge (rows B) H*T))
    (√(3*exp T)) (exp (-3*T/4)) ≤ 1/2

lemma space (g : Game A a t L X B σ) : ∃ T, Space g T := by
  have hn := positive B
  have hH : 0 < H := by have := g.low; have := g.high; omega
  have he : 0 < edge (rows B) H := by unfold edge; positivity
  have he' : edge (rows B) H ≤ 1 := by
    have h1 : (1:ℝ) ≤ H := by exact_mod_cast hH
    have h2 : (1:ℝ) ≤ rows B := by exact_mod_cast hn
    apply div_le_self zero_le_one
    exact one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ h1)
  have hroot : Tendsto (fun x : ℝ => √(exp x)) atTop atTop :=
    tendsto_sqrt_atTop.comp tendsto_exp_atTop
  have hw : Tendsto (fun x : ℝ => exp (1/50*x)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by norm_num : (0:ℝ)<1/50))
  have hf : Tendsto (fun x : ℝ => exp (edge (rows B) H*x)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop he)
  apply Eventually.exists (f:=atTop)
  filter_upwards [Pool.room (2*H),regular (by norm_num : (0:ℝ)<1),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/10)).eventually (eventually_ge_atTop (rows B:ℝ)),
    tendsto_exp_atTop.eventually (eventually_ge_atTop 100),
    hroot.eventually (eventually_ge_atTop (H:ℝ)),
    hroot.eventually (eventually_ge_atTop (2*B.W:ℝ)),
    hroot.eventually (eventually_ge_atTop (tall B.h H:ℝ)),
    hw.eventually (eventually_ge_atTop (3*g.W:ℝ)),hf.eventually (eventually_ge_atTop (X:ℝ)),
    small_cost he he' (Fintype.card B.Idx*H)] with T h1 hr hN hX hh hm hs hw' hx hc
  refine ⟨h1.1,(hr.2 _ hn hN).1,h1.2.2.1,hX,hh,hm,hs,?_,hx,hc ∅ (by simp; positivity)⟩
  apply (mul_le_mul_of_nonneg_right hw' (exp_pos (98*T/100)).le).trans_eq
  rw [← exp_add]; congr 1; ring

def forms {ι : Type} (v : ι → ℕ → ℕ) (L : ℕ) (i : ι ⊕ ι) (j : ℕ) :=
  Sum.elim (fun x => v x j) (fun x => v x L) i

structure Trial (g : Game A a t L X B σ) (T : ℝ) where
  n : ℕ
  v : B.Idx → ℕ → ℕ
  m : B.Idx → ℕ → ℕ
  S : Finset ℕ
  col : Many S T (rows B) n (fun _ => g.W) (forms v L)
  residue : ∀ i j z, At g.r g.W (val (v i j) g.W z) (B.h i j)
  identity : ∀ i j z, val (v i j) g.W z = bulk (B.path i)*(m i z+j)
  equal : ∀ i i' j, B.h i j = B.h i' j → v i j = v i' j
  bounded : ∀ i (j : ℕ), 1 ≤ j → (j:ℝ) ≤ √(exp T) → Bounded S T (v i j) g.W
  small : ∀ i z, z ∈ S → (m i z:ℝ) ≤ 3*exp T

end Signal

end Patterns
