module
public import Patterns.Growth

@[expose] public section

/- Adapted from C. M. Hong (26 December 2026), Erdős Problem 257,
   Growing Prime-Factor Bounds with a Small Radix. Lean certificate,
   https://doi.org/10.5281/zenodo.25645461 (CC BY 4.0).
   Ported from Lean 4.29 to 4.36 and regrouped by topic. -/

/- Signed divisor sums, with a common left factor for all corners. -/
noncomputable section
namespace Patterns
open Finset E257 Matrix
open scoped Classical
variable {P : Scale} {L : ℕ → ℕ} {f : ℕ → ℤ}

def G (f : ℕ → ℤ) (L : ℕ → ℕ) (k n : ℕ) : ℤ :=
  ∑ d ∈ n.divisors with meets L k d, f d

theorem G_zero (f : ℕ → ℤ) (L : ℕ → ℕ) (n : ℕ) : G f L 0 n = contribution f n := by
  simp [G,meets,contribution]

theorem G_step (f : ℕ → ℤ) (L : ℕ → ℕ) (k n : ℕ) (hn : n ≠ 0)
    (hl : L k ≠ 0) (hc : Nat.Coprime n (L k)) :
    G f L k n = G f L k (L k * n) - G f L (k+1) (L k * n) := by
  let B := (L k*n).divisors.filter (meets L k)
  have h1 : B.filter (fun d => Nat.Coprime d (L k)) = n.divisors.filter (meets L k) := by
    ext d
    simp only [B,mem_filter,Nat.mem_divisors,Nat.mul_ne_zero hl hn,hn,ne_eq,
      not_false_eq_true,and_true]
    exact ⟨fun ⟨⟨hd,hm⟩,h⟩ => ⟨h.dvd_of_dvd_mul_left hd,hm⟩,
      fun ⟨hd,hm⟩ => ⟨⟨hd.trans (dvd_mul_left _ _),hm⟩,hc.of_dvd_left hd⟩⟩
  have h2 : B.filter (fun d => ¬ Nat.Coprime d (L k)) =
      (L k*n).divisors.filter (meets L (k+1)) := by
    ext d
    simp only [B,mem_filter,meets,Nat.forall_lt_succ_right,and_assoc]
  have a := sum_filter_add_sum_filter_not B (fun d => Nat.Coprime d (L k)) (f)
  rw [h1,h2] at a
  exact eq_sub_of_add_eq a

theorem telescope (f : ℕ → ℤ) (L y : ℕ → ℕ) (s : ℕ)
    (nz : ∀ i ≤ s, y i ≠ 0)
    (next : ∀ i < s, y (i+1) = L i * y i ∧ Nat.Coprime (y i) (L i)) :
    contribution f (y 0) = (∑ i ∈ range s, (-1:ℤ)^i * G f L i (y (i+1))) +
                  (-1:ℤ)^s * G f L s (y s) := by
  let v : ℕ → ℤ := fun i => (-1:ℤ)^i * G f L i (y i)
  have a : ∀ i < s, (-1:ℤ)^i * G f L i (y (i+1)) = v i - v (i+1) := by
    intro i hi
    obtain ⟨he,hc⟩ := next i hi
    have hl : L i ≠ 0 := by
      intro h
      apply nz (i+1) hi
      rw [he,h,zero_mul]
    dsimp [v]
    rw [G_step f L i (y i) (nz i hi.le) hl hc, ← he,pow_succ]
    ring
  rw [sum_congr rfl (fun i hi => a i (mem_range.mp hi)),sum_range_sub']
  simp [v,G_zero]

theorem fixed {n c : ℕ} (hg : Good P n c) (hl : Labels P L)
    (hn : ¬ Witness (Function.support f) P) : G f L P.s n = G f L P.s c := by
  obtain ⟨e,he,_⟩ := hg.split
  have hcn : c ∣ n := ⟨e,he⟩
  have hc := ne_zero_of_dvd_ne_zero hg.nz hcn
  symm
  apply sum_subset
  · intro d hd
    obtain ⟨h1,h2⟩ := mem_filter.mp hd
    exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors h1).trans hcn,hg.nz⟩,h2⟩
  · intro d hdn hdc
    obtain ⟨h1,h2⟩ := mem_filter.mp hdn
    by_contra ha
    exact hn (cutoff hg hl (show d ∈ Function.support f from ha) (Nat.dvd_of_mem_divisors h1) h2
      fun h => hdc (mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h,hc⟩,h2⟩))

variable {K N r b : ℕ}
variable (f)
theorem G_prefix {L L' : ℕ → ℕ} {l : ℕ} (he : ∀ u < l, L u = L' u) (v : ℕ) :
    G f L l v = G f L' l v := by
  have eq : meets L l = meets L' l := by
    funext d
    exact propext ⟨fun H u hu => by rw [← he u hu]; exact H u hu,
                    fun H u hu => by rw [he u hu]; exact H u hu⟩
  unfold G
  congr 1
  ext d
  simp only [mem_filter,eq]

variable (a : Paths P K N r)
theorem compress :
    ∃ g : ℕ → ℕ → Fin r → Fin N → ℤ, ∀ h < K, ∀ l < P.s, ∀ i j,
      g h l (a.code h l i) j = G f (a.lab i) l (a.y i j h (l+1)) := by
  have H : ∀ h l z j, ∃ v : ℤ, h < K → l < P.s → ∀ i, a.code h l i = z →
      v = G f (a.lab i) l (a.y i j h (l+1)) := by
    intro h l z j
    by_cases h0 : ∃ i, a.code h l i = z
    · obtain ⟨i,hi⟩ := h0
      refine ⟨G f (a.lab i) l (a.y i j h (l+1)),?_⟩
      intro hh hl i' hi'
      obtain ⟨hy,hL⟩ := a.fiber h hh l hl i i' (hi.trans hi'.symm)
      rw [hy j,G_prefix f hL]
    · exact ⟨0,fun _ _ i hi => (h0 ⟨i,hi⟩).elim⟩
  choose g hg using H
  exact ⟨g,fun h hh l hl i j => hg h l _ j hh hl i rfl⟩

def early (b : ℕ) (i j : Fin N) : ℤ :=
  ∑ h ∈ range K, (b:ℤ)^(K-1-h) * contribution f (a.start i j+h+1)

def left (b : ℕ) : Matrix (Fin N) (Slot K P.s r) ℤ :=
  let w := fun h : ℕ => (b:ℤ)^(K-1-h)
  let last := fun (i : Fin N) (h : ℕ) => (-1:ℤ)^P.s * G f (a.lab i) P.s (a.core i h)
  Matrix.of fun i k =>
    match k with
    | none => ∑ h ∈ range K, w h * last i h
    | some (h,l,z) => if z = a.code h l i then w h * (-1:ℤ)^l.val else 0

theorem early_factor (hn : ¬ Witness (Function.support f) P) (b : ℕ) :
    ∃ C : Matrix (Slot K P.s r) (Fin N) ℤ, ∀ i j, early f a b i j = (left f a b*C) i j := by
  obtain ⟨g,hg⟩ := compress f a
  let w := fun h : ℕ => (b:ℤ)^(K-1-h)
  let last := fun (i : Fin N) (h : ℕ) => (-1:ℤ)^P.s * G f (a.lab i) P.s (a.core i h)
  let C : Matrix (Slot K P.s r) (Fin N) ℤ := Matrix.of fun k j =>
    match k with
    | none => 1
    | some (h,l,z) => g h l z j
  refine ⟨C,?_⟩
  intro i j
  unfold early
  rw [Matrix.mul_apply,Fintype.sum_option,Fintype.sum_prod_type]
  simp only [left,C,Matrix.of_apply,mul_one,Fintype.sum_prod_type,ite_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  rw [← Fin.sum_univ_eq_sum_range,← Fin.sum_univ_eq_sum_range,← sum_add_distrib]
  apply sum_congr rfl
  intro h _
  have ht := telescope f (a.lab i) (a.y i j h) P.s (a.nz i j h h.isLt) (a.link i j h h.isLt)
  rw [a.init i j h h.isLt,fixed (a.clean i j h h.isLt) (a.independent i) hn,
    ← Fin.sum_univ_eq_sum_range] at ht
  rw [ht,mul_add,mul_sum,add_comm]
  apply congrArg (fun z => w h * last i h + z)
  apply sum_congr rfl
  intro l _
  rw [hg h h.isLt l l.isLt,mul_assoc]

theorem left_eq (a' : Paths P K N r) (hl : a.lab = a'.lab)
    (hc : a.core = a'.core) (he : a.code = a'.code) :
    left f a b = left f a' b := by
  unfold left
  rw [hl,hc,he]
end Patterns
