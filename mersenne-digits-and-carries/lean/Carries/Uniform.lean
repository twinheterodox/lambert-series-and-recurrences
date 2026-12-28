module
public import Carries.Definitions
public import Carries.Clock
public import Carries.Damping
public import Carries.Inversion

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open scoped Classical
variable {h a b T D : ℕ} [NeZero a] [NeZero b] {r : ℝ} (s : Series r T D)

theorem Series.joint {t : Fin h → ℕ} (ht : Function.Injective t) (u : Space h a b) :
    Tendsto (fun X => freq X (fun m => stamp a b t (unionOf s.S) m = u))
      atTop (𝓝 (1/((a:ℝ)*b^h))) := by
  have he : Fintype.card (Space h a b) = a*b^h := by
    simp [Space,ZMod.card]
  rw [← Nat.cast_pow,← Nat.cast_mul,← he]
  apply inversion
  intro χ hχ
  let l := law a b ht
  by_cases hn : ∃ i, χ (l.e i) ≠ 1
  · obtain ⟨k,hk,hp⟩ := s.between
    apply (s.damp_sample l hk (hp.mono (fun _ hh => hh.1)) hn).congr'
    filter_upwards [hp,eventually_ge_atTop l.top] with X hx hl
    unfold avg
    refine congrArg (· / (X:ℂ)) (sum_congr rfl fun m hm => ?_)
    exact congrArg χ (locked_stamp a b ht s.tower hx.2 hl (mem_range.mp hm))
  push Not at hn
  exact independent_clock hχ hn _ (fun _ => rfl)

theorem Uniform.words {A : Set ℕ} (hu : Uniform A) : Words A := by
  intro h b _ w
  have hl := hu h 1 b Fin.val Fin.val_injective (0,w)
  have he (m) : stamp 1 b Fin.val A m = (0,w) ↔
      ∀ i : Fin h, (count A (m+1+i.val) : ZMod b) = w i := by
    exact ⟨fun e i => congrFun (congrArg Prod.snd e) i,
      fun e => Prod.ext (Subsingleton.elim _ _) (funext e)⟩
  simpa only [he,Nat.cast_one,one_mul] using hl

end Carries
