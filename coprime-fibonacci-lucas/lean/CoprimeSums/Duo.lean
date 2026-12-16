module

public import CoprimeSums.Binet

@[expose] public section
noncomputable section
namespace CoprimeSums
open Finset

open scoped Classical
variable {F : Type} [Field F] {σ : F →+* ℂ} {α δ : F} {S : Set ℕ}

def combined (σ : F →+* ℂ) (α δ : F) (S : Set ℕ) (u v : ℕ → F) (n : ℕ) :=
  if n ∈ S then σ (u n / seqU α δ n + v n / seqV α δ n) else 0

theorem either_weight [CharZero F] (h : Base σ α) (hd : δ = 1 ∨ δ = -1) (u v : F) :
    ((α-δ/α)*u+v ≠ 0 ∨ δ*((α-δ/α)*u-v) ≠ 0) ↔ u ≠ 0 ∨ v ≠ 0 := by
  have ha : α-δ/α ≠ 0 := by simpa only [pow_one] using (nonzero h hd Nat.one_pos).1
  have hδ : δ ≠ 0 := by rcases hd with rfl|rfl <;> simp
  have hi : (α-δ/α)*u+v = 0 ∧ δ*((α-δ/α)*u-v) = 0 ↔ u = 0 ∧ v = 0 := by
    constructor
    · rintro ⟨h₁,h₂⟩
      have he := (mul_eq_zero.mp h₂).resolve_left hδ
      have hu : (α-δ/α)*u = 0 := by
        have ht : (2:F) ≠ 0 := by norm_num
        apply (mul_eq_zero.mp (show 2*((α-δ/α)*u) = 0 by linear_combination h₁ + he)).resolve_left ht
      rw [hu,zero_add] at h₁
      exact ⟨(mul_eq_zero.mp hu).resolve_left ha,h₁⟩
    · rintro ⟨rfl,rfl⟩; simp
  simpa only [not_and_or] using not_congr hi

theorem lucas_weights [NumberField F] (h : Base σ α) (hd : δ = 1 ∨ δ = -1)
    (hp : ∀ n ∈ S, 0 < n) (hs : S.Pairwise Nat.Coprime)
    {u v : ℕ → F} (hf : (Set.range fun n => (u n,v n)).Finite) :
    Summable (combined σ α δ S u v) ∧
      ((∑' n, combined σ α δ S u v n) ∈ Set.range σ ↔ {n ∈ S | u n ≠ 0 ∨ v n ≠ 0}.Finite) := by
  let A (n : ℕ) := (α-δ/α)*u n+v n
  let B (n : ℕ) := δ*((α-δ/α)*u n-v n)
  have hab : (Set.range fun n => (A n,B n)).Finite := by
    apply (hf.image (fun p => ((α-δ/α)*p.1+p.2,δ*((α-δ/α)*p.1-p.2)))).subset
    rintro _ ⟨n,rfl⟩
    exact ⟨_,⟨n,rfl⟩,rfl⟩
  let T := oddPart S
  let f (n : ℕ) := if n ∈ T then σ (four α (A n) (B n) n) else 0
  have hu : T ⊆ S := fun _ hn => hn.1
  obtain ⟨hsum,hiff⟩ := twins h (fun n hn => hp n (hu hn)) (hs.mono hu) hab
  let E := {n ∈ S | Even n}
  have he : E.Finite := (even_exception hs).finite
  have eq (n : ℕ) (hn : n ∉ E) : combined σ α δ S u v n = f n := by
    by_cases hm : n ∈ S
    · have ho := Nat.not_even_iff_odd.mp (show ¬ Even n from fun hh => hn ⟨hm,hh⟩)
      have ht : n ∈ T := ⟨hm,ho⟩
      simp only [combined,ite_eq_left hm,lucas_four h hd ho,f,ite_eq_left ht,A,B]
    · simp [combined,f,T,oddPart,hm]
  have hg (n : ℕ) : combined σ α δ S u v n ∈ Set.range σ := by
    unfold combined; split
    · exact ⟨_,rfl⟩
    · exact ⟨0,map_zero σ⟩
  have hh (n : ℕ) : f n ∈ Set.range σ := by
    unfold f; split
    · exact ⟨_,rfl⟩
    · exact ⟨0,map_zero σ⟩
  have ht : Summable (combined σ α δ S u v) := by
    have hu' : Summable (fun n => combined σ α δ S u v n - f n) :=
      summable_of_ne_finset_zero (s := he.toFinset)
        fun n hn => sub_eq_zero.mpr (eq n (by simpa using hn))
    exact (hu'.add hsum).congr (fun _ => sub_add_cancel ..)
  refine ⟨ht,?_,?_⟩
  · intro hk
    have hz := hiff.mp (finite_shift he ht hsum eq hg hh hk)
    apply (hz.union he).subset
    intro n hn
    by_cases ho : Even n
    · exact .inr ⟨hn.1,ho⟩
    · exact .inl ⟨⟨hn.1,Nat.not_even_iff_odd.mp ho⟩,(either_weight h hd _ _).mpr hn.2⟩
  · intro hk
    refine finite_shift he hsum ht (fun n hn => (eq n hn).symm) hh hg (hiff.mpr (hk.subset ?_))
    exact fun n hn => ⟨hu hn.1,(either_weight h hd _ _).mp hn.2⟩
def recip (σ : F →+* ℂ) (S : Set ℕ) (a : ℕ → F) (n : ℕ) :=
  if n ∈ S then (σ (a n))⁻¹ else 0

theorem lucas_independent [NumberField F] (h : Base σ α) (hd : δ = 1 ∨ δ = -1)
    (hp : ∀ n ∈ S, 0 < n) (hs : S.Pairwise Nat.Coprime) (hi : S.Infinite)
    (r u v : F) (he : σ r + σ u*(∑' n, recip σ S (seqU α δ) n) +
      σ v*(∑' n, recip σ S (seqV α δ) n) = 0) :
    r = 0 ∧ u = 0 ∧ v = 0 := by
  have hu (a b : F) := lucas_weights h hd hp hs (u := fun _ => a) (v := fun _ => b)
    ((Set.finite_singleton (a,b)).subset (by rintro _ ⟨n,rfl⟩; rfl))
  have hU : Summable (recip σ S (seqU α δ)) := by
    refine (hu 1 0).1.congr ?_
    intro n; simp [combined,recip]
  have hV : Summable (recip σ S (seqV α δ)) := by
    refine (hu 0 1).1.congr ?_
    intro n; simp [combined,recip]
  have hv : (∑' n, combined σ α δ S (fun _ => u) (fun _ => v) n) ∈ Set.range σ := by
    refine ⟨-r,?_⟩
    have hh (n : ℕ) : combined σ α δ S (fun _ => u) (fun _ => v) n =
        σ u * recip σ S (seqU α δ) n + σ v * recip σ S (seqV α δ) n := by
      by_cases hn : n ∈ S <;> simp [combined,recip,hn,div_eq_mul_inv]
    simp_rw [hh]
    rw [(hU.mul_left _).tsum_add (hV.mul_left _),hU.tsum_mul_left,hV.tsum_mul_left,map_neg]
    linear_combination -he
  have hz : u = 0 ∧ v = 0 := by
    by_contra! hn
    exact hi (((hu u v).2.mp hv).subset fun _ hm => ⟨hm,or_iff_not_imp_left.mpr (by simpa using hn)⟩)
  rw [hz.1,hz.2,map_zero,zero_mul,zero_mul,add_zero,add_zero] at he
  exact ⟨σ.injective (he.trans (map_zero σ).symm),hz⟩
end CoprimeSums
