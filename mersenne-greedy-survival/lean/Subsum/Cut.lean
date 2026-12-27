module
public import Subsum.Sparse

@[expose] public section

noncomputable section
namespace Subsum
open Finset

variable {m v s w u g e G L D t : ℕ}

theorem cut_at (h : Reach m u s w) (hu : m < u) (hv : v+e = g*u) (hg : 0 < g)
    (he : e+G*s ≤ G*L) (hG : 0 < G) :
    ∃ a i b : ℕ, 0 < a ∧ m < i ∧ v+b = a*i ∧ b ≤ G*L ∧
      Reach m i L w ∧ (G ≤ a ∨ i = w) := by
  have hs : s ≤ L := Nat.le_of_mul_le_mul_left (by omega : G*s ≤ G*L) (by omega)
  by_cases hh : G ≤ g
  · exact ⟨g,u,e,hg,hu,hv,by omega,h.extend hs,.inl hh⟩
  induction h generalizing g e with
  | root => exact ⟨g,_,e,hg,hu,hv,by omega,.root ..,.inr rfl⟩
  | @via u i j s w hj hi hr ih =>
    obtain ⟨hm,_,d,hd,hd'⟩ := child hi
    have hv' : v+(e+g*j) = g*d*i := by
      rw [← add_assoc,hv,← mul_add,← hd']; ring
    have he' : e+g*j+G*(s-j) ≤ G*L := by
      have h₀ := Nat.mul_le_mul_left G hj
      have h₁ := Nat.mul_le_mul_right j (le_of_not_ge hh)
      rw [Nat.mul_sub]; omega
    have hp := Nat.mul_pos hg (by omega : 0 < d)
    by_cases ht : G ≤ g*d
    · exact ⟨g*d,i,e+g*j,hp,hm,hv',by omega,hr.extend (by omega),.inl ht⟩
    · exact ih hm hv' hp he' (by omega) ht

def exceptional (D G L m u : ℕ) : Prop :=
  m < u ∧ ∃ k ∈ Icc 1 G, (k*u+(G*L+L))%D ≤ 2*(G*L+L)

theorem ex_mk (hu : m < u) {k z : ℕ} (hk : k ∈ Icc 1 G)
    (he : k*u+(G*L+L) ≡ z [MOD D]) (hz : z ≤ 2*(G*L+L)) :
    exceptional D G L m u :=
  ⟨hu,k,hk,le_trans (le_of_eq he) ((Nat.mod_le ..).trans hz)⟩

theorem small_ex (hu : m < u) (h : v+L ≡ u+t [MOD D]) (ht : t ≤ 2*L)
    (hg : 2 ≤ g) (hg' : g ≤ G) (he : v+e = g*u) (hb : e ≤ G*L) :
    exceptional D G L m u := by
  refine ex_mk hu (k:=g-1) (mem_Icc.mpr ⟨by omega,by omega⟩)
    (z:=t+e+G*L) ?_ (by omega)
  apply Nat.ModEq.add_left_cancel' u
  have hh := h.add_right (e+G*L)
  rw [Nat.sub_mul,one_mul]
  have := Nat.le_mul_of_pos_left u (show 0 < g by omega)
  convert hh using 1 <;> omega

theorem cut (h : Reach m v L w) (hv : m < v) (hw : w < v)
    (hh : v+L ≡ w+t [MOD D]) (ht : t ≤ 2*L) (hG : 2 ≤ G) (hS : G*L ≤ m) :
    ∃ g u e : ℕ, 0 < g ∧ m < u ∧ u ≤ v ∧ v+e = g*u ∧ e ≤ G*L ∧ Reach m u L w ∧
      (exceptional D G L m u ∨ G ≤ g) := by
  obtain ⟨g,u,e,hg,hu,he,hb,hr,ha⟩ := cut_at h hv (v:=v) (g:=1) (e:=0)
    (by simp) Nat.one_pos (G:=G) (L:=L) (by simp) (by omega : 0 < G)
  have hgg : 2 ≤ g := by
    by_contra! hl
    rw [show g = 1 by omega,one_mul] at he
    omega
  have hgu := Nat.mul_le_mul_right u hgg
  refine ⟨g,u,e,hg,hu,by omega,he,hb,hr,or_iff_not_imp_right.mpr fun hn => ?_⟩
  obtain rfl := ha.resolve_left hn
  exact small_ex hu hh ht (by by_contra! hl; rw [show g = 1 by omega,one_mul] at he; omega)
    (by omega) he hb

end Subsum
