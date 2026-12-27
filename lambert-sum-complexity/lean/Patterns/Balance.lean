module
public import Patterns.Average

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

namespace Layer
open scoped Classical
open Real

def mass (P : Finset ℕ) : ℝ := ∑ p ∈ P, log p

theorem mass_mono {P Q : Finset ℕ} (hs : P ⊆ Q) : mass P ≤ mass Q :=
  sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Real.log_natCast_nonneg _)

theorem mass_union (P Q : Finset ℕ) : mass (P ∪ Q) ≤ mass P + mass Q := by
  unfold mass
  exact le_trans (le_add_of_nonneg_right (b:=∑ p ∈ P ∩ Q, log p)
    (sum_nonneg fun _ _ => log_natCast_nonneg _)) sum_union_inter.le

variable {r W a t R : ℕ} {Z y X : ℝ} {P B : Finset ℕ} {T : Grid r} {c : ℕ → Fin r}
    {f : ℕ → ℤ} {E : Finset (Finset ℕ)}

theorem avail.mass (hp : avail Z B P) :
    Layer.mass P = log (↑(∏ p ∈ P, p) : ℝ) := by
  rw [Layer.mass,Nat.cast_prod,log_prod]
  exact fun p h => Nat.cast_ne_zero.mpr (hp p h).1.ne_zero

def matchAt (W : ℕ) (T : Grid r) (i : Fin r) : Prop :=
  (∏ p ∈ T i true, p) ≡ (∏ p ∈ T i false, p) [MOD W]

lemma match_rows (ht : inside c P T) (hm : ∀ i, matchAt W T i) (x y : Corner r) :
    (∏ p ∈ row T x, p) ≡ (∏ p ∈ row T y, p) [MOD W] := by
  have hd (z : Corner r) : (↑(univ : Finset (Fin r)) : Set (Fin r)).PairwiseDisjoint
      (fun i => T i (z i)) := by
    intro i _ j _ hij
    exact disjoint_left.mpr fun p hi hj => hij
      ((ht _ _ p hi).2.symm.trans (ht _ _ p hj).2)
  rw [row,row,prod_biUnion (hd x),prod_biUnion (hd y),← ZMod.natCast_eq_natCast_iff,
    Nat.cast_prod,Nat.cast_prod]
  refine prod_congr rfl fun i _ => (ZMod.natCast_eq_natCast_iff _ _ _).mpr ?_
  cases x i <;> cases y i
  · exact Nat.ModEq.refl _
  · exact (hm i).symm
  · exact hm i
  exact Nat.ModEq.refl _

def cost : ℕ := 10000000

def Supply (W : ℕ) (B : Finset ℕ) (Z : ℝ) : Prop :=
  ∀ D : Finset ℕ, (D.card:ℝ) ≤ Z → ∀ u : (ZMod W)ˣ,
    ∃ V : Finset ℕ, avail Z (B ∪ D) V ∧ V.card ≤ cost ∧
      mass V ≤ (cost:ℝ)*log Z ∧ (↑(∏ p ∈ V, p) : ZMod W) = u

theorem balance_step [NeZero W] (A : Finset ℕ → ℤ) (ht : inside c P T)
    (hp : avail Z B P) (hw : (W:ℝ) ≤ Z) (hs : Supply W B Z) (hP : (P.card:ℝ) ≤ Z)
    (i : Fin r) :
    ∃ (Q : Finset ℕ) (c' : ℕ → Fin r) (U : Grid r),
      inside c' Q U ∧ avail Z B Q ∧ Q.card ≤ P.card + 2*cost ∧
      mass Q ≤ mass P + 2*cost*log Z ∧ |eval A c P T| ≤ |eval A c' Q U| ∧
      matchAt W U i ∧ ∀ j, j ≠ i → U j = T j := by
  let G := (ZMod W)ˣ
  choose d hd hd' hd'' hd''' using hs P hP
  have dis (u : G) : Disjoint P (d u) :=
    disjoint_left.mpr fun p h h' => (hd u p h').2.2 (mem_union_right _ h)
  have hd0 (u : G) : avail Z B (d u) := fun p h => ⟨(hd u p h).1,(hd u p h).2.1,
    fun hb => (hd u p h).2.2 (mem_union_left _ hb)⟩
  have sub (b) : T i b ⊆ P := fun p h => (ht _ _ p h).1
  let g (b) : G := ZMod.unitOfCoprime _ ((hp.sub (sub b)).coprime (NeZero.pos W) hw).symm
  let e := Equiv.mulLeft ((g false)⁻¹ * g true)
  obtain ⟨u,k,hu⟩ := correction A ht i d e dis
  obtain ⟨hi,hsig⟩ := hu _ rfl
  refine ⟨_,_,_,hi,(hp.union (hd0 u)).union (hd0 (e u)),?_,?_,hsig,?_,?_⟩
  · refine (card_union_le _ _).trans ((Nat.add_le_add (card_union_le _ _) (hd' (e u))).trans ?_)
    change P.card + (d u).card + cost ≤ _
    have := hd' u
    omega
  · exact (mass_union _ _).trans ((add_le_add (mass_union _ _) (hd'' (e u))).trans (by
      change mass P + mass (d u) + _ ≤ _
      linarith [hd'' u]))
  · simp only [matchAt,addRow,ite_true,reps,Bool.false_eq_true,ite_false]
    rw [prod_union ((dis u).mono_left (sub true)),prod_union ((dis (e u)).mono_left (sub false)),
      ← ZMod.natCast_eq_natCast_iff,Nat.cast_mul,Nat.cast_mul,hd''',hd''']
    change (g true : ZMod W) * ↑u = (g false : ZMod W) * ↑(e u)
    rw [← Units.val_mul,← Units.val_mul]
    apply congrArg Units.val
    simp [e,← mul_assoc]
  intro j hj
  funext b
  exact ite_eq_right hj

structure Balanced (f : ℕ → ℤ) (a t r W : ℕ) (B : Finset ℕ) (Z y : ℝ) where
  P : Finset ℕ
  T : Grid r
  c : ℕ → Fin r
  pos : 0 < r
  clean : avail Z B P
  sorted : inside c P T
  matchAll : ∀ i, matchAt W T i
  count : P.card ≤ t*r + r*(2*cost)
  weight : mass P ≤ t * log y + r * (2*cost*log Z)
  signal : (t:ℤ) ≤ (eval (coeff f a) c P T)^2

theorem Family.balance [NeZero W] (h : Family f a r Z B y E) (hr : 0 < r)
    (hw : (W:ℝ) ≤ Z) (hs : Supply W B Z) (he : E.card = t)
    (hlen : (↑(t*r + r*(2*cost):ℕ) : ℝ) ≤ Z) :
    Nonempty (Balanced f a t r W B Z y) := by
  let A := coeff f a
  have step (I : Finset (Fin r)) :
      ∃ (P : Finset ℕ) (c : ℕ → Fin r) (T : Grid r),
        inside c P T ∧ avail Z B P ∧ P.card ≤ t*r + I.card*(2*cost) ∧
        mass P ≤ t*log y + I.card*(2*cost*log Z) ∧ (t:ℤ) ≤ (eval A c P T)^2 ∧
        ∀ i ∈ I, matchAt W T i := by
    induction I using Finset.induction_on with
    | empty =>
      obtain ⟨c,u,hu⟩ := h.large hr
      rw [he] at hu
      refine ⟨E.biUnion id,c,splitGrid c (E.biUnion id) u,split_inside _,?_,?_,?_,?_,by simp⟩
      · intro p hp
        obtain ⟨V,hv,hp⟩ := mem_biUnion.mp hp
        exact h.clean V hv p hp
      · refine card_biUnion_le.trans ((sum_le_sum (g:=fun _ => r) (fun V hv =>
          (h.exactSize V hv).le)).trans ?_)
        simp [he]
      · have hd : (E:Set (Finset ℕ)).PairwiseDisjoint id := fun V hv U hu => h.separate V hv U hu
        rw [mass,sum_biUnion hd]
        refine (sum_le_sum (g:=fun _ => log y) ?_).trans (by simp [he])
        intro V hv
        rw [show (∑ p ∈ id V, log p) = mass V from rfl,(h.clean V hv).mass]
        exact log_le_log (Nat.cast_pos.mpr (h.clean V hv).prod_pos) (h.small V hv)
      · rw [split_eval]
        exact hu
    | @insert i I hi ih =>
      obtain ⟨P,c,T,ht,hp,hc,hm,hg,hw'⟩ := ih
      have H := hc.trans (Nat.add_le_add_left
        (Nat.mul_le_mul_right _ (show I.card ≤ r by simpa using card_le_univ I)) _)
      obtain ⟨Q,k,U,hu,hq,hq',hm',hg',hi',hj⟩ :=
        balance_step A ht hp hw hs ((Nat.cast_le.mpr H).trans hlen) i
      rw [card_insert_of_notMem hi,Nat.succ_mul,Nat.cast_add,Nat.cast_one]
      refine ⟨Q,k,U,hu,hq,by omega,by linarith,hg.trans (sq_le_sq.mpr hg'),?_⟩
      intro j hj'
      rcases mem_insert.mp hj' with rfl|hj'
      · exact hi'
      have hne : j ≠ i := by rintro rfl; contradiction
      rw [matchAt,hj j hne]
      exact hw' j hj'
  obtain ⟨P,c,T,ht,hp,hc,hm,hg,hi⟩ := step univ
  rw [card_univ,Fintype.card_fin] at hc hm
  exact ⟨⟨P,T,c,hr,hp,ht,fun i => hi i (mem_univ _),hc,hm,hg⟩⟩

end Layer

end Patterns
