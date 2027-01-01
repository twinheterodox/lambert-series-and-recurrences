module
public import NormalLambert.Upper
@[expose] public section
namespace NormalLambert
open LargeBases Filter
open scoped Classical Topology
noncomputable section
variable {a c f g : Row} {n i j k q b m : ℕ} {x : ℝ}

lemma path (P : ℕ → Row → Prop) (hf : Digits k f) (h : P m f)
    (congr : ∀ n a c, Digits k a → Digits k c → cut n a = cut n c → P n a → P n c)
    (step : ∀ n ≥ m, ∀ a, Digits k a → P n a →
      ∃ j < k, P (n+1) (Function.update a (n+1) j)) :
    ∃ a, Digits k a ∧ cut m a = cut m f ∧ ∀ n ≥ m, P n a := by
  let S (t : ℕ) := {a : Row // Digits k a ∧ P (m+t) a}
  have advance (t : ℕ) (s : S t) : ∃ u : S (t+1), cut (m+t) u.val = cut (m+t) s.val := by
    obtain ⟨j,hj,hj'⟩ := step (m+t) (by omega) s.val s.property.1 s.property.2
    exact ⟨⟨_,s.property.1.write (Nat.succ_pos _) hj,hj'⟩, cut_eq.mpr
      fun i hi => Function.update_of_ne (show i ≠ m+t+1 by omega) _ _⟩
  let d : (t : ℕ) → S t := Nat.rec (motive:=S) ⟨f,hf,h⟩ (fun t s => (advance t s).choose)
  have stable (i r t : ℕ) (hi : i ≤ m+r) (hrt : r ≤ t) : (d t).val i = (d r).val i := by
    induction t, hrt using Nat.le_induction with
    | base => rfl
    | succ t hrt ih =>
      exact (cut_eq.mp (advance t (d t)).choose_spec i (by omega)).trans ih
  let a : Row := fun i => (d i).val i
  have ha : Digits k a := ⟨(d 0).property.1.1, fun i => (d i).property.1.2 i⟩
  have eq (t) : cut (m+t) (d t).val = cut (m+t) a := by
    apply cut_eq.mpr
    intro i hi
    rcases le_total t i with hti|hit
    · exact (stable i t i hi hti).symm
    · exact stable i i t (by omega) hit
  refine ⟨a,ha,(eq 0).symm,?_⟩
  rintro n hn
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hn
  exact congr (m+t) _ _ (d t).property.1 ha (eq t) (d t).property.2

lemma tile {v y z : ℝ} (hk : 0 < k) (_hv : 0 < v) (hz : v ≤ z)
    (hl : 0 ≤ y) (hu : y ≤ ((k:ℝ)-1)*v+z) :
    ∃ j < k, 0 ≤ y - j*v ∧ y - j*v ≤ z := by
  induction k with
  | zero => omega
  | succ k ih =>
    push_cast at hu
    by_cases h : (k:ℝ)*v ≤ y
    · exact ⟨k,by omega,by linarith,by linarith⟩
    have hp : 0 < k := by
      by_contra! hn
      rw [Nat.eq_zero_of_le_zero hn,Nat.cast_zero,zero_mul] at h
      contradiction
    obtain ⟨i,hi,hl',hu'⟩ := ih hp (by linarith)
    exact ⟨i,by omega,hl',hu'⟩

lemma cell_full (hk : 2 ≤ k) (hc : Digits k c) (hx : x ∈ cell k c m) :
    ∃ f, Digits k f ∧ cut m f = cut m c ∧ code k f = x := by
  let P (n : ℕ) (a : Row) := x ∈ cell k a n
  have congr (n a d) (ha : Digits k a) (hd : Digits k d) (he : cut n a = cut n d) :
      P n a → P n d := by
    unfold P cell
    rw [(idx_eq ha hd n).mpr he]
    exact id
  have step (n : ℕ) (_hn : m ≤ n) (a : Row) (ha : Digits k a) (hp : P n a) :
      ∃ j < k, P (n+1) (Function.update a (n+1) j) := by
    rw [show P n a = (x ∈ cell k a n) by rfl,cell,Set.mem_Icc] at hp
    have e := scale_succ hk n
    obtain ⟨j,hj,h₁,h₂⟩ := tile (show 0 < k by omega) (scale_pos hk (n+1)) le_rfl
      (sub_nonneg.mpr hp.1) (by linarith [hp.2])
    have he : cut n (Function.update a (n+1) j) = cut n a :=
      cut_eq.mpr (fun i hi => Function.update_of_ne (show i ≠ n+1 by omega) _ _)
    refine ⟨j,hj,?_⟩
    unfold P cell
    rw [Set.mem_Icc,idx,Function.update_self,(idx_eq (ha.write (by omega) hj) ha n).mpr he]
    push_cast
    constructor <;> linarith [congrArg ((idx k a n:ℝ) * ·) e]
  obtain ⟨f,hf,he,hp⟩ := path P hc hx congr step
  refine ⟨f,hf,he,sub_eq_zero.mp (abs_nonpos_iff.mp ?_)⟩
  refine ge_of_tendsto (scale_small hk) ?_
  filter_upwards [eventually_ge_atTop m] with n hn
  have h₁ : x ∈ cell k f n := hp n hn
  have h₂ := in_cell hk hf n
  rw [cell,Set.mem_Icc] at h₁ h₂
  rw [abs_le]
  constructor <;> linarith

lemma pref_write (b n : ℕ) (a : Row) (j : ℕ) :
    pref b (Function.update a (n+1) j) (n+1) = pref b a n + j * w b (n+1) := by
  rw [pref_step,Function.update_self,pref_congr (g:=a) (fun i hi =>
    Function.update_of_ne (show i ≠ n+1 by omega) _ _)]

end
end NormalLambert
