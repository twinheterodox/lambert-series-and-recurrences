module

public import PrimeWords.Rational

@[expose] public section
noncomputable section
namespace PrimeWords
open Finset


variable {α : Type} {χ : ℕ → Option α} {b C R : ℕ} {f : ℕ → ℤ}
open scoped Classical

def trim (D : Finset α) (χ : ℕ → Option α) (n : ℕ) : Option ↥D :=
  (χ n).bind fun a => if h : a ∈ D then some ⟨a,h⟩ else none

theorem trim_some (D : Finset α) (χ : ℕ → Option α) (n : ℕ) (a : ↥D) :
    trim D χ n = some a ↔ χ n = some a.val := by
  unfold trim
  cases e : χ n with
  | none => simp
  | some c =>
    simp only [Option.bind_some]
    split
    · simp [Subtype.ext_iff]
    next h =>
      have hn : c ≠ a.val := fun he => h (he.symm ▸ a.property)
      simp [hn]

theorem trim_rich (D : Finset α) (hc : Rich χ) : Rich (trim D χ) := by
  intro a
  simpa only [trim_some] using hc a.val

theorem trim_value (hb : 2 ≤ b) (D : Finset α) (χ : ℕ → Option α) (x : List ↥D) :
    ordered (trim D χ) b x = ordered χ b (x.map Subtype.val) := by
  have he (l : List ℕ) (u : List ↥D) :
      l.map (trim D χ) = u.map some ↔ l.map χ = (u.map Subtype.val).map some := by
    induction l generalizing u with
    | nil => cases u <;> simp
    | cons p l ih =>
      cases u with
      | nil => simp
      | cons a u =>
        simp only [List.map_cons,List.cons.injEq,trim_some,ih u]
  rw [ordered_formula hb,ordered_formula hb]
  exact tsum_congr fun m => by
    have h : layer (trim D χ) x m ↔ layer χ (x.map Subtype.val) m :=
      and_congr_right fun _ => he _ _
    by_cases ht : layer (trim D χ) x m
    · rw [ite_eq_left ht,ite_eq_left (h.mp ht)]
    · rw [ite_eq_right ht,ite_eq_right (mt h.mpr ht)]

theorem lift_word (D : Finset α) {x : List α} (hx : ∀ a ∈ x, a ∈ D) :
    ∃ v : List ↥D, v.map Subtype.val = x := by
  induction x with
  | nil => exact ⟨[],rfl⟩
  | cons a x ih =>
    obtain ⟨v,hv⟩ := ih (fun b hb => hx b (List.mem_cons_of_mem _ hb))
    exact ⟨⟨a,hx _ (by simp)⟩::v,by simp [hv]⟩

/-- The joint criterion holds even for an infinite palette. -/
theorem joint_rationality (hb : 2 ≤ b) (hc : Rich χ) (hf : Sparse f R C)
    (I : Finset (List α)) (q : List α → ℚ) (hn : ∀ x ∈ I, x ≠ []) :
    (∃ r : ℚ, (∑ x ∈ I, (q x:ℝ)*ordered χ b x)+lambert b f = r) ↔
      (∀ x ∈ I, q x = 0) ∧ (Function.support f).Finite := by
  let D := I.biUnion List.toFinset
  have aux (x : List α) : ∃ v : List ↥D, x ∈ I → v.map Subtype.val = x := by
    by_cases hx : x ∈ I
    · obtain ⟨v,hv⟩ := lift_word D (x:=x) (fun a ha =>
        mem_biUnion.mpr ⟨x,hx,List.mem_toFinset.mpr ha⟩)
      exact ⟨v,fun _ => hv⟩
    exact ⟨[],fun h => (hx h).elim⟩
  choose V hv using aux
  have hi : Set.InjOn V I := fun x hx y hy he => by
    rw [← hv x hx,← hv y hy,he]
  have hn' (v) (hm : v ∈ I.image V) : v ≠ [] := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hm
    intro he
    exact hn _ hx ((hv x hx).symm.trans (by rw [he];rfl))
  have ht := finite_joint hb (trim_rich D hc) hf (I.image V)
    (fun v => q (v.map Subtype.val)) hn'
  rw [sum_image hi] at ht
  have hs (x) (hx : x ∈ I) :
      (q ((V x).map Subtype.val):ℝ)*ordered (trim D χ) b (V x) =
        (q x:ℝ)*ordered χ b x := by rw [trim_value hb,hv _ hx]
  rw [sum_congr rfl hs,forall_mem_image] at ht
  rw [ht]
  exact and_congr_left' (forall_congr' fun x => forall_congr' fun hx => by rw [hv _ hx])

end PrimeWords
