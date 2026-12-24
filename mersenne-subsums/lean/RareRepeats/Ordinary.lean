module

public import RareRepeats.FullSum
public import RareRepeats.Thin
public import RareRepeats.DyadicWalk

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

/-- Arbitrary finite decisions, continued along an injection of Cantor space
into the set of sums. -/
def Continuum (L : ℕ → Prop) :=
  ∀ (a : ℕ → Bool) (h : ℕ), ∃ f : (ℕ → Bool) → ℕ → Bool,
    Function.Injective (fun c => subsum (f c)) ∧
    ∀ c, (∀ i ≤ h, f c i = a i) ∧ Endless (f c) ∧ Liouville (subsum (f c)) ∧
      SparseDigits L (subsum (f c)) ∧ ¬Thin (f c)

open RareRepeats.Path Trial Filter

theorem ordinary {L : ℕ → Prop} (hp : PrimeEstimate) (hw : Irrational W)
    (ho : ThinObstruction) (hl : Ready L) : Continuum L := by
  intro a h
  obtain ⟨d,hd,h'⟩ := available hp
  obtain ⟨n,hn⟩ := eventually_atTop.mp ((h' L hl).and (eventually_ge_atTop (40+h)))
  have hh := (hn n le_rfl).2
  have hs : ReadyFrom d L n := ⟨by omega,hd,fun N hN => (hn N hN).1⟩
  obtain ⟨x,hx,hu⟩ := mesh_start (partialSum a n) n
  let s : State := ⟨n,a,emptyBits⟩
  have hv : Valid (binaryPlan d L) x s := by
    refine ⟨hs,?_⟩
    simpa [Path.rest,s,tab,cost,Path.take,emptyBits] using hu
  have hq : Rational x := ⟨_,by positivity,hx⟩
  let u := binaryRule d L hw hq
  let v := u.run hv
  have hc (c) : (v c).Clear := u.clear hv _ (fun _ => rfl)
  have he (c) : (v c).h 0 = n := by unfold v;rw [Walk.h,u.start]
  have hm (c) : Clears (2^(edge ((v c).h 0))) x := by rwa [he]
  refine ⟨fun c => (v c).a,?_,fun c => ⟨fun i hi => u.agree hv c i (show i ≤ n by omega),
    (v c).binary_results ho (hc c) (hm c)⟩⟩
  intro c c' heq
  apply u.distinct trivial (fun s v => (fork hw hq s v).property) hv
  have hf (c) : Expansion x (v c).b (edge n) := by
    have hv := (v c).binary_expansion (hc c) (hm c)
    rwa [he] at hv
  apply (hf c).unique (hf c')
  rw [←(v c).binary_eq (hc c),←(v c').binary_eq (hc c')]
  exact heq

theorem listed (hp : PrimeEstimate) (dy : DyadicEstimate) :
    Continuum Nat.Prime ∧ Continuum IsSquare ∧
    (∃ L, Quadratic L ∧ Continuum L ∧ Repeats L) :=
  ⟨ordinary hp fullSum (obstruction dy) (ready_prime hp),
    ordinary hp fullSum (obstruction dy) ready_square,
    common,list_size,ordinary hp fullSum (obstruction dy) (ready_common hp),
    representations hp (ready_common hp)⟩

end RareRepeats

/-- The repeat construction only needs the prime estimate. -/
theorem RareRepeats.common_repeats (hp : RareRepeats.PrimeEstimate) :
    ∃ L, RareRepeats.Trial.Quadratic L ∧ RareRepeats.Repeats L :=
  ⟨RareRepeats.Trial.common,RareRepeats.Trial.list_size,
   RareRepeats.representations hp (RareRepeats.Trial.ready_common hp)⟩
