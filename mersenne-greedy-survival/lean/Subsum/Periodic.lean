module
public import Subsum.Cycle
public import Subsum.FiniteCover

@[expose] public section

noncomputable section
namespace Subsum
open Finset

open scoped Classical
variable {D m L N J H h n X : ℕ} {s : Bool} {T : Finset ℤ} {c : ℝ}

theorem Ready.large (hr : Ready D m L N J H h) : 1 ≤ D := Nat.zero_lt_of_lt hr.fit

theorem Ready.mod_pos (hr : Ready D m L N J H h) (s : Bool) : 0 < modulus D s := by
  have := (modulus_bounds hr.large s).1
  have : 0 < 2^D := by positivity
  omega

theorem periodic_slice (hr : Ready D m L N J H h) (hn : m < n) (hn' : 2*n ≤ N)
    (l : ℤ) (he : ∀ a ∈ T, ⌊(a:ℝ)/modulus D s⌋ = l)
    (hi : ∀ a ∈ T, Signal m n ((a:ℝ)/modulus D s - c)) :
    (#T:ℝ) ≤ 55*2^D*u m*u (12*h*H) := by
  let b := modulus D s
  have hp : 0 < (b:ℝ) := by exact_mod_cast hr.mod_pos s
  obtain ⟨S,hS⟩ := hr.pack n hn hn'
  let U := suspects (zone D m (c-l)) (observe D L (phase c) (revs s D)) m N L S
  have hb : (#U:ℝ) * u D ≤ 11*u m*u (12*h*H) := hr.bound hn hn' hS _ _ _
  refine (union_cost (S:=T) (T:=U) (r:=5) (fun A a => Encodes A D ((a:ℝ)/b-l)) ?_ ?_).trans ?_
  · intro a ha
    have hl : ⌊(a:ℝ)/b⌋ = l := he a ha
    have hm := Int.floor_le ((a:ℝ)/b)
    have hn := Int.lt_floor_add_one ((a:ℝ)/b)
    rw [hl] at hm hn
    obtain ⟨A,hA,hx⟩ := encode (z:=(a:ℝ)/b-l) (by linarith) (by linarith) D
    obtain ⟨h₀,h₁,P,hP⟩ := hi a ha
    change 0 ≤ (a:ℝ)/b-c at h₀
    change (a:ℝ)/b-c ≤ u m at h₁
    refine ⟨A,marked (zone_mem hA hr.fit.le ?_) hP hn' hS
      (periodic_projects (cyclic hr.large s a) l hx hS c),hx⟩
    exact abs_le.mpr (by constructor <;> linarith [hx.1,hx.2,anti hr.fit.le,up m])
  · intro A _
    have hu : (b:ℝ) * u D ≤ 2 := by
      rw [u,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
      exact_mod_cast (modulus_bounds hr.large s).2
    refine (nearby_integers (c:=(b:ℝ)*(l+piece A 1 D)) (by norm_num : (0:ℝ) ≤ 2) ?_).trans
      (by norm_num)
    intro a ha
    obtain ⟨ht,hg⟩ := (mem_filter.mp ha).2
    have hh := mul_le_mul_of_nonneg_left ht hp.le
    have hj := mul_le_mul_of_nonneg_left hg hp.le
    rw [mul_sub,mul_div_cancel₀ _ hp.ne'] at hh hj
    exact abs_le.mpr (by constructor <;> linarith)
  · rw [u,← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)] at hb
    linarith

def belongs (k j : ℤ) := k = j

theorem periodic_signal (hr : Ready D m L N J H h) (hn' : 2*n ≤ N)
    (hi : ∀ a ∈ T, Signal m n ((a:ℝ)/modulus D s - c)) :
    (#T:ℝ) ≤ 110*2^D*u m*u (12*h*H) := by
  rcases T.eq_empty_or_nonempty with ht|⟨a,ha⟩
  · rw [ht,card_empty,Nat.cast_zero]; have := up m; have := up (12*h*H); positivity
  have hn := (hi a ha).lt
  refine (union_cost (S:=T) (T:={⌊c⌋,⌊c⌋+1}) (r:=55*2^D*u m*u (12*h*H))
    (fun l a => belongs ⌊(a:ℝ)/modulus D s⌋ l) ?_
    (fun l _ => periodic_slice (T:=T.filter fun a => belongs ⌊(a:ℝ)/modulus D s⌋ l) hr hn hn' l (fun _ h => (mem_filter.mp h).2)
      (fun a h => hi a (mem_filter.mp h).1))).trans ?_
  · intro a ha
    obtain ⟨h₁,h₂,_⟩ := hi a ha
    have hu : u m ≤ 1 := by simpa [u] using anti (Nat.zero_le m)
    have hlo := Int.floor_mono (show c ≤ (a:ℝ)/modulus D s by linarith)
    have hhi := Int.floor_mono (show (a:ℝ)/modulus D s ≤ c+1 by linarith)
    rw [Int.floor_add_one] at hhi
    exact ⟨⌊(a:ℝ)/modulus D s⌋,by simp only [mem_insert,mem_singleton]; omega,rfl⟩
  · rw [card_pair (by omega)]
    push_cast
    exact le_of_eq (by ring)

theorem periodic_miss (hr : Ready D m L N J H h) (hx : 2*X ≤ N)
    (hi : ∀ a ∈ T, Miss m X ((a:ℝ)/modulus D s - c)) :
    (#T:ℝ) ≤ X*(110*2^D*u m*u (12*h*H)) := by
  simpa using union_cost (T:=Icc 1 X) (S:=T)
    (fun n a => Signal m n ((a:ℝ)/modulus D s - c))
    (fun a ha => (hi a ha).signal) (fun _ hn =>
      periodic_signal (s:=s) (c:=c) hr (by have := (mem_Icc.mp hn).2; omega)
        (fun _ ha => (mem_filter.mp ha).2))

end Subsum
