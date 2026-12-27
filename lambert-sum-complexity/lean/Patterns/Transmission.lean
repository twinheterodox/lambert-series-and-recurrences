module
public import Patterns.Capacity

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

namespace Signal
open E257 Sieve Real
open scoped Classical
variable {A : Set ℕ} {a b n t D Z k P H L K : ℕ}
open CRT Prism
variable {s l M W₀ r₀ X j y Q r : ℕ}
variable {B : Bundle K H s l M Z W₀ r₀ (s/2)} {σ : B.Idx → Bool}
variable {g : Game A a t L X B σ} {z : ℕ} {T : ℝ}
variable {m : ℕ}

def Supports (A : Set ℕ) (b P : ℕ) (B : Bundle K H s l M Z W₀ r₀ (s/2))
    (e : Decoder A b r) (σ : B.Idx → Bool) (x : B.Idx → ℕ) :=
  (∀ i, (e.Q:ℝ)*E257.T A b (x i+K) < (b:ℝ)^K ∧
    (σ i = true ↔ 2^P < E257.T A b (x i+K))) ∧
  (∀ j, 1 ≤ j → j ≤ K → ∀ w ∈ univ.image (fun i => B.h i j),
    Readable A Z (small r₀ W₀ j) K (fun i : {i // B.h i j = w} => B.path i)
      (fun i => count A (x i+j)))

theorem send (e : Decoder A b r) (h : Calibration A a b K t P r L X)
    (ho : Origin a L H W₀ r₀) (hh : L ≤ H)
    (hx : Z ≤ X) (hz : top K ≤ Z)
    (hc : ∀ y : ℕ, 0 < y → y ≤ top K → s*2^M + P + Ω y ≤ K)
    (hs : Trial.Shield B)
    (hl : K+1+16*weight s t (Fintype.card B.Idx) ≤ H)
    (hp : (rows B:ℝ)*Trial.budget b (rows B) K < 2^P)
    (σ : B.Idx → Bool) : ∃ x, Supports A b P B e σ x := by
  obtain ⟨g⟩ := Game.create ho h.stage.low hh A t X σ
  obtain ⟨T,hT⟩ := space g
  obtain ⟨d⟩ := prepare g hT
  obtain ⟨z,c⟩ := d.select hT hl hs h.stage.base hp
  refine ⟨fun i => d.m i z,c.interval h (by exact_mod_cast e.pos) e.le,?_⟩
  intro j hj hj' w hw
  obtain ⟨i,_,hi⟩ := mem_image.mp hw
  have : Nonempty {i // B.h i j = w} := ⟨i,hi⟩
  obtain ⟨ha,ha'⟩ := base_size ho hj'
  exact c.fibre hx hz hj hj' (hc _ ha ha') (fun i : {i // B.h i j = w} => i.val)
    (fun i i' => i.property.trans i'.property.symm)

theorem transmission (h : Cap A Z K s m) (hl : K*4^s*m < (2^l)^s)
    (hb : 2 ≤ b) (ho : Origin a L H W₀ r₀) (e : Decoder A b r)
    (hs : ∀ σ, ∃ x, Supports A b P B e σ x) : False := by
  choose x hx using hs
  let f (j : Fin K) (σ : B.Idx → Bool) (i : B.Idx) := count A (x σ i+(j.val+1))
  apply incompatible (B:=B) h hl f
  · intro σ σ' he
    funext i
    have h₁ := (hx σ).1 i
    have h₂ := (hx σ').1 i
    have ht := e.equal hb h₁.1 h₂.1 (by
      intro j hj hj'
      have hw := congrFun (he ⟨j-1,by omega⟩) i
      simpa only [f,Nat.sub_add_cancel hj] using hw)
    exact Bool.eq_iff_iff.mpr (h₁.2.trans (ht ▸ h₂.2.symm))
  · intro j
    obtain ⟨ha,ha'⟩ := base_size ho (show j.val+1 ≤ K from j.isLt)
    obtain ⟨X,_,hX⟩ := B.mid
    refine ⟨_,⟨ha,ha',fun i => (B.line i).card,X,fun i => ?_⟩,fun σ =>
      (hx σ).2 _ (by omega) j.isLt⟩
    rw [hX,min_eq_right (by omega)]

open Box
variable {β u : ℝ} {c : ℕ}

structure Targets (b K s l M D P m : ℕ) : Prop where
  capacity : K*4^s*m < (2^l)^s
  factors : ∀ y : ℕ, 0 < y → y ≤ top K → s*2^M + P + Ω y ≤ K
  sample : ∀ n : ℕ, 0 < n → n ≤ 2*bound K s D ^ s → (n:ℝ)*Trial.budget b n K < 2^P

theorem obstruction (gt : PrimeProgressions) (hb : 2 ≤ b)
    (ha : 0 < a) (ht : Tendsto (height A a) atTop atTop)
    (e : Decoder A b r) (hr : a*a ≤ r) (hp : P < r) (hk : 8*r ≤ K)
    (d : Layout K s D c l M u β) (h : Targets b K s l M D P m)
    (hz : top K ≤ Z) : ¬ Cap A Z K s m := by
  intro Hcap
  obtain ⟨t,_,hv,hv'⟩ := slow ht (b^(2*K)) 0 P
  obtain ⟨L,v,hvL,hh⟩ := depth_exists hb ha hr hp hk hv
  obtain ⟨X,hX⟩ := stabilizes A a (t+P)
  let R := bound K s D ^ s
  let H := L+K+1+16*weight s t R
  have hH : L ≤ H := by unfold H; omega
  obtain ⟨W,r₀,ho,hs⟩ := origin ha hvL (2*(2*R)*H) H
  obtain ⟨B,hB⟩ := d.rows gt (by have := hh.low; omega : K+1 ≤ H) ho.pos ho.spare (s/2) Z
  have hN : rows B ≤ 2*R := Nat.mul_le_mul_left _ hB
  have hc : Calibration A a b K t P r L (max Z X) :=
    ⟨ha,hh,hv',fun D h => hX D (h.reduce (le_max_right _ _))⟩
  apply transmission (B:=B) (P:=P) Hcap h.capacity hb ho e
  apply send e hc ho hH (le_max_left _ _) hz h.factors _ _ (h.sample _ (positive B) hN)
  · exact fun p hp hp' => hs p hp (hp'.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hN)))
  · have h' : weight s t (Fintype.card B.Idx) ≤ weight s t R :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hB) (Nat.mul_le_mul_left _ hB)
    unfold H; omega

#print axioms Patterns.Signal.obstruction
end Signal

end Patterns
