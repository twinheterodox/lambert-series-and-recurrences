module
public import CoprimeSums.Gold

@[expose] public section
noncomputable section
namespace CoprimeSums
open Real IntermediateField Finset
open scoped goldenRatio Classical
theorem lucas_formula (n : ℕ) : (lucas n : ℝ) = φ^n + ψ^n := by
  induction n using Nat.twoStepInduction with
  | zero => norm_num [lucas]
  | one => simp [lucas, goldenRatio_add_goldenConj]
  | more n ha hb =>
    rw [lucas, Nat.cast_add, ha, hb, pow_add φ n 2, pow_add ψ n 2, goldenRatio_sq, goldenConj_sq,
      pow_succ, pow_succ]
    ring

theorem binet {n : ℕ} (hn : Odd n) (u v : ℝ) :
    term n u v = kernel (φ⁻¹^n) (v+√5*u) (v-√5*u) := by
  have h : ψ^n = -(φ^n)⁻¹ := by
    rw [← inv_pow, inv_goldenRatio, hn.neg_pow, neg_neg]
  rw [term, kernel, lucas_formula, coe_fib_eq, h, inv_pow]
  have hp : 1 < φ^n := one_lt_pow₀ one_lt_goldenRatio hn.pos.ne'
  generalize φ^n = x at *
  have hx : 0 < x := by linarith
  have h1 : x-x⁻¹ ≠ 0 := by linarith [inv_lt_one_of_one_lt₀ hp]
  have h2 : x+x⁻¹ ≠ 0 := by positivity
  have h3 : 1-(x⁻¹)^4 ≠ 0 :=
    sub_ne_zero.mpr (pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ hp) (by decide : 4 ≠ 0)).ne'
  rw [sub_neg_eq_add, ← sub_eq_add_neg]
  rw [div_div_eq_mul_div, div_add_div _ _ h2 h1]
  apply (div_eq_div_iff (mul_ne_zero h2 h1) h3).mpr
  field_simp
  ring

theorem even_exception {S : Set ℕ} (hs : S.Pairwise Nat.Coprime) :
    {n ∈ S | Even n}.Subsingleton := by
  intro m hm n hn
  by_contra h
  have hd := Nat.dvd_gcd hm.2.two_dvd hn.2.two_dvd
  rw [(hs hm.1 hn.1 h).gcd_eq_one] at hd
  exact (by decide : ¬ 2 ∣ 1) hd

theorem weighted_criterion {S : Set ℕ} (hs : S.Pairwise Nat.Coprime)
    {u v : ℕ → ℝ} (hu : family u v) :
    Summable (weighted S u v) ∧
      ((∑' n, weighted S u v n) ∈ K ↔ (active S u v).Finite) := by
  let a := fun n => v n + √5*u n
  let b := fun n => v n - √5*u n
  have ha : family a b := by
    constructor
    · intro i
      have hm := K.mul_mem (mem_adjoin_simple_self ℚ (√5 : ℝ)) (hu.1 i).1
      exact ⟨K.add_mem (hu.1 i).2 hm, K.sub_mem (hu.1 i).2 hm⟩
    · exact (hu.2.image (fun p => (p.2+√5*p.1, p.2-√5*p.1))).subset
        (by rintro _ ⟨i,rfl⟩; exact ⟨_, ⟨i,rfl⟩,rfl⟩)
  have hz (n : ℕ) : a n = 0 ∧ b n = 0 ↔ u n = 0 ∧ v n = 0 := by
    dsimp [a,b]
    constructor
    · rintro ⟨h₁,h₂⟩
      exact ⟨(mul_eq_zero.mp (show √5*u n = 0 by linarith)).resolve_left (by positivity),
        by linarith⟩
    · rintro ⟨h₁,h₂⟩; simp [h₁,h₂]
  let E := {n ∈ S | Even n}
  have he : E.Finite := (even_exception hs).finite
  let e : ℕ → ℝ := fun n => if n ∈ E then term n (u n) (v n) else 0
  have ez : ∀ i ∉ he.toFinset, e i = 0 := by simp [e]; grind
  have es : Summable e := summable_of_ne_finset_zero ez
  have ek : (∑' n, e n) ∈ K := by
    rw [tsum_eq_sum ez]
    apply K.sum_mem
    intro i hi
    rw [show e i = term i (u i) (v i) from ite_eq_left (he.mem_toFinset.mp hi)]
    exact K.add_mem (K.div_mem (hu.1 i).1 (K.natCast_mem _))
      (K.div_mem (hu.1 i).2 (K.natCast_mem _))
  have eq : weighted S u v = fun n => expanded (oddPart S) a b n + e n := by
    funext n
    by_cases hn : Even n
    · simp [weighted, expanded, oddPart, e, E, hn, ← Nat.not_even_iff_odd]
    · simp [weighted, expanded, oddPart, e, E, hn, Nat.not_even_iff_odd.mp hn,
        binet (Nat.not_even_iff_odd.mp hn), a, b]
  have hf : (active (oddPart S) a b).Finite ↔ (active S u v).Finite := by
    have heq (i) : a i ≠ 0 ∨ b i ≠ 0 ↔ u i ≠ 0 ∨ v i ≠ 0 := by
      simpa only [not_and_or] using not_congr (hz i)
    constructor
    · intro hf
      apply (hf.union he).subset
      intro i hi
      by_cases hi' : Even i
      · exact Or.inr ⟨hi.1,hi'⟩
      · exact Or.inl ⟨⟨hi.1,Nat.not_even_iff_odd.mp hi'⟩,(heq i).mpr hi.2⟩
    · intro hf
      exact hf.subset (fun i hi => ⟨hi.1.1,(heq i).mp hi.2⟩)
  obtain ⟨hsum,hiff⟩ := golden_input hs a b ha
  rw [eq]
  refine ⟨hsum.add es, ?_⟩
  rw [hsum.tsum_add es, ← hf, ← hiff]
  exact ⟨fun h' => by simpa using K.sub_mem h' ek, fun h' => K.add_mem h' ek⟩

private theorem const_family {u v : ℝ} (hu : u ∈ K) (hv : v ∈ K) :
    family (fun _ => u) (fun _ => v) :=
  ⟨fun _ => ⟨hu,hv⟩,(Set.finite_singleton (u,v)).subset (by rintro _ ⟨n,rfl⟩; rfl)⟩

theorem independence {S : Set ℕ} (hs : S.Pairwise Nat.Coprime) (hi : S.Infinite)
    (r u v : ℝ) (hr : r ∈ K) (hu : u ∈ K) (hv : v ∈ K)
    (eq : r + u*(∑' n : ℕ, if n ∈ S then (1:ℝ)/n.fib else 0) +
      v*(∑' n : ℕ, if n ∈ S then (1:ℝ)/lucas n else 0) = 0) :
    r = 0 ∧ u = 0 ∧ v = 0 := by
  have hf := (weighted_criterion hs (const_family K.one_mem K.zero_mem)).1
  have hl := (weighted_criterion hs (const_family K.zero_mem K.one_mem)).1
  unfold weighted term at hf hl
  simp only [zero_div, add_zero, zero_add] at hf hl
  have hz : u = 0 ∧ v = 0 := by
    by_contra hn
    have hm : (∑' n, weighted S (fun _ => u) (fun _ => v) n) = -r := by
      rw [add_assoc] at eq
      rw [← hf.tsum_mul_left, ← hl.tsum_mul_left,
        ← (hf.mul_left u).tsum_add (hl.mul_left v)] at eq
      rw [← eq_neg_of_add_eq_zero_right eq]
      apply tsum_congr
      intro i
      by_cases hx : i ∈ S <;> simp [weighted,term,hx,div_eq_mul_inv]
    have hfin := (weighted_criterion hs (const_family hu hv)).2.mp (hm ▸ K.neg_mem hr)
    exact hi (hfin.subset fun _ hx => ⟨hx, not_and_or.mp hn⟩)
  obtain ⟨rfl,rfl⟩ := hz
  exact ⟨by simpa using eq,rfl,rfl⟩

/-- Recover a vector from the residual block values by ruling out a greatest difference. -/
theorem recover {F : Type} [Field F] (D : Finset ℕ) (hp : ∀ d ∈ D, 0 < d) (A : ℕ → ℕ → F)
    (diag : ∀ d ∈ D, A d d ≠ 0) (x y : ℕ → F)
    (rows : ∀ d ∈ D, (∑ e ∈ D with d ∣ e, A d e*x e) =
      ∑ e ∈ D with d ∣ e, A d e*y e) :
    ∀ d ∈ D, x d = y d := by
  intro i hi
  by_contra hn
  let B := D.filter fun e => x e ≠ y e
  have hb : B.Nonempty := ⟨i,mem_filter.mpr ⟨hi,hn⟩⟩
  let d := B.max' hb
  obtain ⟨hd,hne⟩ := mem_filter.mp (max'_mem B hb)
  let U := D.filter fun e => d ∣ e
  have hdu : d ∈ U := mem_filter.mpr ⟨hd,dvd_refl d⟩
  have z := rows d hd
  rw [← add_sum_erase U _ hdu, ← add_sum_erase U (fun e => A d e*y e) hdu] at z
  have sub : (∑ e ∈ U.erase d, A d e*x e) = ∑ e ∈ U.erase d, A d e*y e := by
    refine sum_congr rfl fun e he => ?_
    obtain ⟨hne',heu⟩ := mem_erase.mp he
    obtain ⟨hed,dv⟩ := mem_filter.mp heu
    have : x e = y e := by
      by_contra hh
      exact hne' (le_antisymm (le_max' B e (mem_filter.mpr ⟨hed,hh⟩))
        (Nat.le_of_dvd (hp e hed) dv))
    rw [this]
  rw [sub] at z
  exact hne (mul_left_cancel₀ (diag d hd) (add_right_cancel z))

/-- The same record can be used for every row. Its alphabet must contain
at least as many elements as the set of prescribed count vectors. -/
theorem record_bound {F X Y : Type} [Field F] [Fintype X] [Fintype Y]
    (D : Finset ℕ) (hp : ∀ d ∈ D, 0 < d) (A : ℕ → ℕ → F)
    (diag : ∀ d ∈ D, A d d ≠ 0) (counts : X → ℕ → F)
    (sep : ∀ x y, (∀ d ∈ D, counts x d = counts y d) → x = y)
    (record : X → Y) (decode : Y → ℕ → F)
    (eq : ∀ x d, d ∈ D → decode (record x) d =
      ∑ e ∈ D with d ∣ e, A d e * counts x e) :
    Fintype.card X ≤ Fintype.card Y := by
  apply Fintype.card_le_of_injective record
  intro x y h
  apply sep
  apply recover D hp A diag
  intro d hd
  rw [← eq x d hd, ← eq y d hd, h]

end CoprimeSums
