module

public import CoprimeSums.Many

@[expose] public section
noncomputable section
namespace CoprimeSums
open Finset

namespace World
open scoped Classical

theorem segment {S : Set ℕ} (hi : S.Infinite) (hp : ∀ n ∈ S, 1 < n)
    (L : ℕ) (hl : 0 < L) :
    ∃ X, ∃ T : Finset ℕ, L ≤ X ∧ (∀ n, n ∈ T ↔ n ∈ S ∧ n ≤ X) ∧ #T = L := by
  let g (X : ℕ) := (Icc 1 X).filter fun n => n ∈ S
  have key (X n : ℕ) : n ∈ g X ↔ n ∈ S ∧ n ≤ X := by
    unfold g; rw [mem_filter,mem_Icc]
    exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨(hp n h.1).le,h.2⟩,h.1⟩⟩
  have ex : ∃ X, L ≤ #(g X) := by
    obtain ⟨t,ht,he⟩ := hi.exists_subset_card_eq L
    refine ⟨t.sup id, he.ge.trans (card_le_card ?_)⟩
    exact fun n hn => (key _ _).mpr ⟨ht hn,le_sup (f := id) hn⟩
  let X := Nat.find ex
  have hx : L ≤ #(g X) := Nat.find_spec ex
  have hle : L ≤ X := hx.trans ((card_filter_le _ _).trans (by simp))
  refine ⟨X,g X,hle,key X,le_antisymm ?_ hx⟩
  have hx' : ¬ L ≤ #(g (X-1)) := Nat.find_min ex (show X-1 < X by omega)
  have sub : g X ⊆ insert X (g (X-1)) := by
    intro n hn
    obtain ⟨hs,hh⟩ := (key _ _).mp hn
    rw [mem_insert,key]
    exact or_iff_not_imp_left.mpr fun h => ⟨hs,by omega⟩
  exact (card_le_card sub).trans ((card_insert_le _ _).trans (by omega))

theorem room {m D H : ℕ} (hd : D = 2^m) (hh : H = 2^(4*m)) (hb : 32 ≤ D) :
    2*H*D.factorial^2 ≤ 2^H ∧ H^4 ≤ 2^(H/2) := by
  have hn : m+1 ≤ D := by rw [hd]; exact Nat.lt_two_pow_self
  have hl : 32*D^2 ≤ H := by
    have he : H = D^2 * D^2 := by rw [hd,hh,←pow_mul,←pow_add]; ring_nf
    rw [he]
    exact Nat.mul_le_mul_right _ (hb.trans (Nat.le_self_pow (by decide) _))
  have hk := Nat.mul_le_mul_right D hn
  have hs : D ≤ D^2 := Nat.le_self_pow (by decide) _
  constructor
  · refine (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.factorial_le_pow D) 2)).trans ?_
    have he : D^D = 2^(m*D) := by rw [pow_mul,←hd]
    rw [he,←pow_mul,show 2*H = 2^(4*m+1) by rw [hh,pow_succ,mul_comm],←pow_add]
    apply Nat.pow_le_pow_right (by decide)
    linarith only [hl,hk,hs,hn]
  · rw [hh,←pow_mul,←hh]
    apply Nat.pow_le_pow_right (by decide)
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr (by omega)

theorem choose {S : Set ℕ} (hi : S.Infinite) (hp : ∀ n ∈ S, 1 < n)
    (hc : S.Pairwise Nat.Coprime) (m : ℕ) (ι : Type) [Fintype ι]
    (ha : 32+Fintype.card ι ≤ 2^m) :
    ∃ w : World, w.S = S ∧ w.m = m ∧ w.stocked ι := by
  let D := 2^m
  let H := 2^(4*m)
  obtain ⟨hr,hv⟩ := room (show D = 2^m from rfl) (show H = 2^(4*m) from rfl) (by omega)
  obtain ⟨X,T,hx,hg,ht⟩ := segment hi hp (2^H) (Nat.two_pow_pos _)
  let w : World := ⟨S,hc,hp,m,D,H,X,rfl,rfl,hr.trans hx,T,hg,ht⟩
  refine ⟨w,rfl,rfl,?_⟩
  have hh : D ≤ H := w.hd
  have h3 : 0 < H^3 := pow_pos w.hh _
  have h4 : 11*H^3 + Fintype.card ι*H < H^4 := by
    have h5 := Nat.mul_lt_mul_of_pos_right (show 11+Fintype.card ι < H by omega) h3
    linarith only [h5,Nat.mul_le_mul_left (Fintype.card ι) (show H ≤ H^3 from Nat.le_self_pow (by decide) _)]
  change 11*H^3 + Fintype.card ι*(H*2^(H/2)) < 2^H
  calc
    _ ≤ (11*H^3 + Fintype.card ι*H)*2^(H/2) := by
      rw [add_mul,mul_assoc (Fintype.card ι)]
      exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)) _
    _ < 2^(H/2)*2^(H/2) := Nat.mul_lt_mul_of_pos_right (h4.trans_le hv) (Nat.two_pow_pos _)
    _ ≤ _ := by rw [←pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)

end World
end CoprimeSums
