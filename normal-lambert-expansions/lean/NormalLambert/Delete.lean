module
public import NormalLambert.Recover
public import Mathlib.RingTheory.Algebraic.Cardinality
public import Mathlib.Algebra.MonoidAlgebra.Cardinal

@[expose] public section
namespace NormalLambert
open LargeBases Filter Polynomial
noncomputable section
open scoped Classical

def signed (b : ℕ) (c : ℕ → ℤ) : ℝ := ∑' i : ℕ, (c i:ℝ)/((b:ℝ)^i-1)
def limited (M : ℕ) (c : ℕ → ℤ) := ∀ i, |c i| ≤ M
def liftRecord (M : ℕ) (c : ℕ → ℤ) (n : ℕ) := (c n + M).toNat
variable {U : Set ℕ} {b M R : ℕ} {c : ℕ → ℤ} {T : Set ℝ} {h : ℝ → ℝ}

lemma lift_bound (hb : 2 ≤ b) (hc : limited M c) : Bound (liftRecord M c) b (2*M) := by
  refine ⟨hb,fun n => ?_⟩
  have := abs_le.mp (hc n)
  unfold liftRecord
  omega

lemma lift_value (hb : 2 ≤ b) (hc : limited M c) :
    Summable (fun i : ℕ => (c i:ℝ)/((b:ℝ)^i-1)) ∧
    signed b c = value (liftRecord M c) b - value (fun _ => M) b := by
  have h1 := converges hb (lift_bound hb hc).bound
  have h2 := converges hb (M:=M) (f:=fun _ => M) (fun _ => le_rfl)
  have he : (fun i : ℕ => (c i:ℝ)/((b:ℝ)^i-1)) =
      (fun i => (liftRecord M c i:ℝ)/((b:ℝ)^i-1) - (M:ℝ)/((b:ℝ)^i-1)) := by
    funext i
    have h := abs_le.mp (hc i)
    have hx : (liftRecord M c i:ℤ) = c i + M := by unfold liftRecord; omega
    rw [← sub_div]
    congr 1
    exact_mod_cast (by omega : c i = (liftRecord M c i:ℤ) - M)
  unfold signed value
  rw [he]
  exact ⟨h1.sub h2,h1.tsum_sub h2⟩

def candidates (T : Set ℝ) (U : Set ℕ) (b M : ℕ) : Set (ℕ → ℤ) :=
  {c | limited M c ∧ (∀ n ∈ U, c n = 0) ∧ signed b c ∈ T ∧ (Function.support c).Infinite}

/-- Once U is fixed, each forbidden total leaves at most countably
many exceptional records. The finite initial segment identifies each. -/
lemma few (hT : T.Countable) (hb : 2 ≤ b) (hu : Controls U b (2*M) R) :
    (candidates T U b M).Countable := by
  let := hT.to_subtype
  let encode (a : candidates T U b M) : (Fin (R+1) → ℤ) × T :=
    (fun n => a.1 n, ⟨signed b a.1,a.2.2.2.1⟩)
  apply Set.countable_coe_iff.mp
  apply Function.Injective.countable (f:=encode)
  intro a a' h
  have hp : (fun n : Fin (R+1) => a.1 n) = (fun n : Fin (R+1) => a'.1 n) :=
    congrArg Prod.fst h
  have he : signed b a.1 = signed b a'.1 := congrArg Subtype.val (congrArg Prod.snd h)
  rw [(lift_value hb a.2.1).2,(lift_value hb a'.2.1).2] at he
  have hh := hu _ _ (lift_bound hb a.2.1) (lift_bound hb a'.2.1) (sub_left_inj.mp he)
    (fun n hn => by simp only [liftRecord,a.2.2.1 n hn,a'.2.2.1 n hn])
    (fun n hn => by
      have he' : a.1 n = a'.1 n := congrFun hp ⟨n,by omega⟩
      simp only [liftRecord,he'])
  apply Subtype.ext
  funext n
  have ht := congrFun hh n
  have h1 := abs_le.mp (a.2.1 n)
  have h2 := abs_le.mp (a'.2.1 n)
  unfold liftRecord at ht
  omega

lemma thin (hh : Tendsto h atTop atTop) (A : Set (ℕ → ℤ)) (ha : A.Countable)
    (hs : ∀ c ∈ A, (Function.support c).Infinite) :
    ∃ V, Sparse h V ∧ ∀ c ∈ A, ∃ n ∈ V, c n ≠ 0 := by
  let := ha.to_subtype
  let P (i : Option A) (L : Finset ℕ) := ∀ a, i = some a → ∃ n ∈ L, a.1 n ≠ 0
  have hp (i : Option A) : ∃ B : ℕ, ∀ N : ℕ, ∃ L : Finset ℕ,
      L.card ≤ B ∧ (∀ n ∈ L, N < n) ∧ P i L := by
    cases i with
    | none => exact ⟨0,fun _ => ⟨∅,le_rfl,by simp,by simp [P]⟩⟩
    | some a =>
      refine ⟨1,fun N => ?_⟩
      obtain ⟨n,hn,hN⟩ := (hs a.1 a.2).exists_gt N
      refine ⟨{n},by simp,by simpa,?_⟩
      intro a' he
      cases he
      exact ⟨n,Finset.mem_singleton_self _,hn⟩
  obtain ⟨V,hv,_,hP⟩ := sparsify hh 0 P hp
  refine ⟨V,hv,fun c hc => ?_⟩
  obtain ⟨L,hl,h⟩ := hP (some ⟨c,hc⟩)
  obtain ⟨n,hn,hc⟩ := h _ rfl
  exact ⟨n,hl hn,hc⟩

lemma alg_countable : {x : ℝ | IsAlgebraic ℚ x}.Countable := by
  refine (Set.countable_iUnion (fun p : ℚ[X] =>
    (p.aroots ℝ).toFinset.countable_toSet)).mono ?_
  rintro x ⟨p,hp,hx⟩
  exact Set.mem_iUnion.mpr ⟨p,Multiset.mem_toFinset.mpr (mem_aroots.mpr ⟨hp,hx⟩)⟩

/-- The countable exceptional sets may be removed simultaneously,
even when the cap on the number of observations grows arbitrarily slowly. -/
theorem avoid (hh : Tendsto h atTop atTop) (hT : T.Countable) :
    ∃ U, Sparse h U ∧ 2 ∈ U ∧
      (∀ a a', Digits 4 a → Digits 4 a' → value a 2 = value a' 2 →
        (∀ n ∈ U, a n = a' n) → a = a') ∧
      ∀ (b M : ℕ) c, 2 ≤ b → limited M c → (∀ n ∈ U, c n = 0) →
        (Function.support c).Infinite → signed b c ∉ T := by
  have h2 : Tendsto (fun X => h X / 2) atTop atTop := hh.atTop_div_const (by norm_num)
  obtain ⟨U,hu,hi,hc,hr⟩ := universal h2
  let A := ⋃ b : ℕ, ⋃ M : ℕ, candidates T U (b+2) M
  have ha : A.Countable := by
    apply Set.countable_iUnion
    intro b
    apply Set.countable_iUnion
    intro M
    obtain ⟨R,hR⟩ := hc (b+2) (2*M) (by omega)
    exact few hT (by omega) hR
  have hs : ∀ c ∈ A, (Function.support c).Infinite := by
    intro c hm
    obtain ⟨_,hm⟩ := Set.mem_iUnion.mp hm
    obtain ⟨_,hm⟩ := Set.mem_iUnion.mp hm
    exact hm.2.2.2
  obtain ⟨V,hv,hV⟩ := thin h2 A ha hs
  refine ⟨U ∪ V,sparse_union hu hv,Or.inl hi,
    fun a a' h1 h2 he hz => hr a a' h1 h2 he (fun n hn => hz n (Or.inl hn)),?_⟩
  intro b M c hb hl hz hsup ht
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hb
  have hm : c ∈ A := Set.mem_iUnion.mpr ⟨j,Set.mem_iUnion.mpr
    ⟨M,hl,fun n hn => hz n (Or.inl hn),ht,hsup⟩⟩
  obtain ⟨n,hn,he⟩ := hV c hm
  exact he (hz n (Or.inr hn))

def restrictOff (U : Set ℕ) (c : ℕ → ℤ) (n : ℕ) := if n ∈ U then 0 else c n

theorem deletion (hh : Tendsto h atTop atTop) :
    ∃ U, Sparse h U ∧ 2 ∈ U ∧
      (∀ a a', Digits 4 a → Digits 4 a' → value a 2 = value a' 2 →
        (∀ n ∈ U, a n = a' n) → a = a') ∧
      ∀ (b M : ℕ) c, 2 ≤ b → limited M c → {n | n ∉ U ∧ c n ≠ 0}.Infinite →
        Summable (fun i : ℕ => (restrictOff U c i:ℝ)/((b:ℝ)^i-1)) ∧
        Transcendental ℚ (signed b (restrictOff U c)) := by
  obtain ⟨U,hu,hi,hr,ha⟩ := avoid hh alg_countable
  refine ⟨U,hu,hi,hr,fun b M c hb hc hs => ?_⟩
  have hl : limited M (restrictOff U c) := by
    intro n
    unfold restrictOff
    split
    · simp
    · exact hc n
  exact ⟨(lift_value hb hl).1,ha b M _ hb hl (fun n hn => by simp [restrictOff,hn])
    (hs.mono (fun n hn => by simpa [Function.mem_support,restrictOff,hn.1] using hn.2))⟩

end
end NormalLambert
