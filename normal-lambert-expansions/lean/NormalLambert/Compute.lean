module
public import NormalLambert.Expansion
@[expose] public section
namespace NormalLambert
open LargeBases Finset
open scoped Classical
noncomputable section

variable {a c d f g p : Row} {n i j k q b m L : ℕ} {x y : ℝ}

def digit (b : ℕ) (x : ℝ) : ℕ := (⌊x⌋ % b).toNat

lemma digit_cast (hb : 2 ≤ b) (x : ℝ) :
    (digit b x : ℤ) = ⌊x⌋ % b := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

lemma digit_lt (hb : 2 ≤ b) (x : ℝ) : digit b x < b := by
  have h := Int.emod_lt_of_pos ⌊x⌋ (show 0 < (b:ℤ) by omega)
  rw [← digit_cast hb x] at h
  exact_mod_cast h

lemma digit_mod (hb : 2 ≤ b) (x : ℝ) : (digit b x:ℤ) ≡ ⌊x⌋ [ZMOD b] := by
  rw [digit_cast hb x]
  exact Int.emod_emod _ _

lemma digit_shift (hb : 2 ≤ b) {z : ℤ} (h : x = y + z) :
    (digit b x:ℤ) ≡ digit b y + z [ZMOD b] := by
  refine (digit_mod hb x).trans ?_
  rw [h,Int.floor_add_intCast]
  exact (digit_mod hb y).symm.add (Int.ModEq.refl _)

lemma digit_of (hb : 2 ≤ b) (hi : i < b) {z : ℤ}
    (hl : b*(z:ℝ)+i ≤ x) (hu : x < b*(z:ℝ)+i+1) : digit b x = i := by
  have hh : ⌊x⌋ = (b:ℤ)*z+i := Int.floor_eq_iff.mpr (by push_cast;exact ⟨hl,hu⟩)
  apply Nat.ModEq.eq_of_lt_of_lt _ (digit_lt hb _) hi
  apply Int.natCast_modEq_iff.mp
  refine (digit_mod hb x).trans ?_
  rw [hh,Int.modEq_iff_dvd]
  exact ⟨-z, by ring⟩

lemma factor {w : ℕ} (hd : i ∈ w.properDivisors) :
    ∃ j, 2 ≤ j ∧ w = i*j := by
  obtain ⟨⟨j,hj⟩,hle⟩ := Nat.mem_properDivisors.mp hd
  refine ⟨j,?_,hj⟩
  by_contra! h
  rcases (show j=0 ∨ j=1 by omega) with rfl|rfl <;> simp_all

lemma before (h : L < n) (hj : j ≤ L) (hd : i ∈ (n+j).properDivisors) : i < n := by
  obtain ⟨r,hr,he⟩ := factor hd
  have := Nat.mul_le_mul_left i hr
  omega

lemma window_congr (b : ℕ) (h : L < n) (he : ∀ i < n, a i = d i) (c : Row) :
    window b (L+1) a c n = window b (L+1) d c n := by
  apply sum_congr rfl
  intro j hj
  unfold coeff
  congr 3
  apply sum_congr rfl
  intro i hi
  rw [joinRow,joinRow,he _ (before h (Nat.le_of_lt_succ (mem_range.mp hj)) hi)]

def predict (b m L : ℕ) (x : ℝ) (p c : Row) (n : ℕ) : ℕ :=
  Nat.strongRecOn (motive:=fun _ => ℕ) n fun i rec =>
    if i ≤ m then p i else
    digit b ((b:ℝ)^i*x - window b (L+1) (fun j => if h : j < i then rec j h else 0) c i)

lemma predict_start (hi : i ≤ m) : predict b m L x p c i = p i := by
  rw [predict,Nat.strongRecOn_eq,ite_eq_left hi]

lemma predict_next (hm : L ≤ m) (hi : m < i) :
    predict b m L x p c i = digit b ((b:ℝ)^i*x - window b (L+1) (predict b m L x p c) c i) := by
  conv => lhs; rw [predict,Nat.strongRecOn_eq,ite_eq_right (not_le.mpr hi)]
  apply congrArg (fun a => digit b ((b:ℝ)^i*x-a))
  refine window_congr b (by omega : L < i) ?_ c
  intro j hj
  simp only [dite_eq_left hj,predict]

lemma predict_lt (hb : 2 ≤ b) (hm : L ≤ m) (hi : m < i) :
    predict b m L x p c i < b := by
  rw [predict_next hm hi]
  exact digit_lt hb _

lemma correct (hb : 2 ≤ b) (hm : L ≤ m) (ha : Digits b a) (hc : Digits k c)
    (hx : value (joinRow b a c) b = x) (hp : cut m p = cut m a)
    (ht : ∀ i, m < i → i ≤ n →
      NormalLambert.remainder b a i + scale b L * (((i:ℝ)+L+2)*(b*k:ℕ)) < 1) :
    predict b m L x p c n = a n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn : n ≤ m
    · rw [predict_start hn,cut_eq.mp hp n hn]
    have h : m < n := by omega
    rw [predict_next hm h,window_congr (d:=a) b (by omega)
      (fun i hi => ih i hi (fun j h₁ h₂ => ht j h₁ (by omega)))]
    obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    obtain ⟨z,hz⟩ := scan hb ha hc i L
    rw [hx] at hz
    have hr := residual_bound hb ha hc (i+1+L)
    have hu := ht (i+1) h le_rfl
    push_cast at hr hu
    rw [Nat.succ_eq_add_one i,hz]
    apply digit_of hb (ha.2 _) (z:=z)
    · linarith [mul_nonneg (scale_pos hb L).le hr.1,(rem_bounds hb ha (i+1)).2.1]
    · linarith [mul_le_mul_of_nonneg_left hr.2 (scale_pos hb L).le]

end
end NormalLambert
