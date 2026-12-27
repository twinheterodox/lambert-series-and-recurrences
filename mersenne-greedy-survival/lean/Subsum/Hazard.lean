module
public import Subsum.Collision

@[expose] public section

noncomputable section
namespace Subsum
open Finset

open scoped Classical
variable {D G m L N h v w : ℕ} {C : ℝ}

def edgeLoss (D m L : ℕ) : ℝ := 2/(D:ℝ)*(m+L+1:ℝ)
def cutLoss (D G L h : ℕ) (C : ℝ) : ℝ :=
  ((G:ℝ)*L+1)*2*((2*h+1:ℝ) * (G*(((G:ℝ)+1)/D * (2*(G*L+L:ℝ)+1)))) +
  ((2*L+1:ℝ)*2/G)*((2*h+1:ℝ)*C)

def border (D m L v : ℕ) := m < v ∧ (v%D ≤ m ∨ D < v%D+L)

theorem border_mass (hd : m < D) (hs : L ≤ m) :
    Thin (border D m L) (edgeLoss D m L) := by
  refine (remainder (Nat.zero_lt_of_lt hd) Nat.one_pos L (m+L)).weaken ?_ ?_
  · rintro v ⟨hv,h⟩
    rw [one_mul]
    refine ⟨by omega,?_,?_⟩
    · by_contra! hh
      rw [Nat.mod_eq_of_lt (by omega : v < D)] at h
      omega
    · rw [Nat.add_mod, Nat.mod_eq_of_lt (hs.trans_lt hd)]
      rcases h with h|h
      · exact (Nat.mod_le ..).trans (by omega)
      · rw [Nat.mod_eq_sub_mod h.le]
        exact (Nat.mod_le ..).trans (by have := Nat.mod_lt v (by omega : 0 < D); omega)
  · norm_num [edgeLoss]

def overlap (D m L N v : ℕ) :=
  m < v ∧ v ≤ N ∧ ∃ w < v, Reach m v L w ∧ ∃ t ≤ 2*L, v+L ≡ w+t [MOD D]

theorem overlap_mass (hg : 2 ≤ G) (hs : 2*(G*L+L) ≤ m) (hd : m < D)
    (hn : N ≤ 2^h) (hc : Control (rel m L N) C) :
    Thin (overlap D m L N) (cutLoss D G L h C) := by
  have he := exception_mass (Nat.zero_lt_of_lt hd) hs
  have hl := thin_lift (f:=lost D G L m) (B:=((G:ℝ)*L+1)*2) he (by positivity) hn
    (fun u hu => lost_mass D G L m (mem_Icc.mp hu).1)
  have hr := thin_lift (f:=normal D G L m N) (B:=(2*L+1:ℝ)*2/G) (site_mass hc)
    (by positivity) hn (fun u _ => normal_mass (by omega) (by omega) hd N u)
  refine (hl.either hr).weaken ?_ le_rfl
  rintro v ⟨hv,hv',w,hw,hw',t,ht,heq⟩
  obtain ⟨g,u,e,hg',hu,hu',hb,hb',hr,ha⟩ := cut hw' hv hw heq ht hg (by omega)
  have hi : u ∈ Icc 1 N := mem_Icc.mpr ⟨by omega,by omega⟩
  by_cases hex : exceptional D G L m u
  · exact .inl ⟨u,hi,hex,e,mem_range.mpr (by omega),by omega,
      by rw [hb]; exact Nat.le_mul_of_pos_left _ hg',by rw [hb,Nat.mul_mod_left]⟩
  · exact .inr ⟨u,hi,⟨hu,hex⟩,w,site_mem hu (by omega) hr,t,mem_range.mpr (by omega),
      by omega,heq,g,ha.resolve_left hex,e,hb',hb⟩

def hazard (D m L N v : ℕ) := border D m L v ∨ overlap D m L N v

def hitsSome (m L N : ℕ) (P : ℕ → Prop) (y : ℕ) := ∃ v ∈ sites m L N y, P v

theorem transfer {P : ℕ → Prop} {A : ℝ} (hc : Control (rel m L N) C) (hp : Thin P A) :
    Thin (hitsSome m L N P) (C*A) := by
  refine (hc.bound hp (Icc 1 N)).mono (fun _ => flag_nn _) (fun y => ?_) le_rfl
  by_cases he : hitsSome m L N P y
  · rw [flag,ite_eq_left he]
    obtain ⟨i,hi,h⟩ := he
    have hn := (mem_filter.mp hi).2
    have hm := (mem_filter.mp hi).1
    refine le_trans ?_ (single_le_sum (s:=Icc 1 N)
      (f:=fun t => rel m L N y t * flag (P t)) (fun t _ => mul_nonneg (rel_nn ..) (flag_nn _)) hm)
    rw [rel,ite_eq_left hn,flag,ite_eq_left h,one_mul]
  · rw [flag,ite_eq_right he]
    exact (hc.bound hp _).nn y

end Subsum
