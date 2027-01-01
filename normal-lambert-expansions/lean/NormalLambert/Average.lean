module
public import NormalLambert.Mixing
public import NormalLambert.Shift

@[expose] public section
namespace NormalLambert
open Finset
open scoped Classical
noncomputable section

abbrev Test := Row → ℝ

def Stable (i : ℕ) (F : Test) := ∀ c d, Apart c d i → F c = F d

def avgAt (k i : ℕ) (F : Test) (c : Row) : ℝ :=
  (∑ j ∈ range k, F (Function.update c i j))/k

def average (k : ℕ) : List ℕ → Test → Test
  | [], F => F
  | i::s, F => average k s (avgAt k i F)

def centred (k : ℕ) (s : List ℕ) (F : Test) (c : Row) := F c - average k s F c

variable {F G : Test} {s : List ℕ} {i j k N b : ℕ} {c d : Row}

lemma change_one (c : Row) (i j : ℕ) : Apart (Function.update c i j) c i :=
  fun _ h => Function.update_of_ne h _ _

lemma Apart.write (h : Apart c d i) (j u : ℕ) :
    Apart (Function.update c j u) (Function.update d j u) i := by
  intro t ht
  by_cases he : t = j
  · simp [he]
  rw [Function.update_of_ne he,Function.update_of_ne he,h _ ht]

lemma Stable.avg (h : Stable i F) (k j : ℕ) : Stable i (avgAt k j F) := by
  intro c d he
  unfold avgAt
  rw [sum_congr rfl (fun u _ => h _ _ (he.write j u))]

lemma Stable.center (h : Stable i F) (k : ℕ) (s : List ℕ) : Stable i (centred k s F) := by
  have ha : Stable i (average k s F) := by
    induction s generalizing F with
    | nil => exact h
    | cons j s ih => exact ih (h.avg k j)
  exact fun c d he => sub_eq_sub_iff_add_eq_add.mpr (by rw [h _ _ he,ha _ _ he])

lemma avg_total (hk : 2 ≤ k) (hi : 1 ≤ i) (hi' : i ≤ N) (F : Test) :
    ∑ c ∈ words k N, avgAt k i F c = ∑ c ∈ words k N, F c := by
  let U := (words k N) ×ˢ range k
  let swap := fun z : Row × ℕ => (Function.update z.1 i z.2,z.1 i)
  have hs (z) (hz : z ∈ U) : swap z ∈ U := by
    obtain ⟨hc,hj⟩ := mem_product.mp hz
    obtain ⟨hd,h⟩ := (mem_words (by omega : 0 < k)).mp hc
    refine mem_product.mpr ⟨(mem_words (by omega : 0 < k)).mpr
      ⟨hd.write hi (mem_range.mp hj),?_⟩,mem_range.mpr (hd.2 i)⟩
    intro n hn
    change Function.update z.1 i z.2 n = 0
    rw [Function.update_of_ne (by omega : n ≠ i),h n hn]
  have he (z) (_ : z ∈ U) : swap (swap z) = z := by
    simp [swap,Function.update_idem,Function.update_eq_self]
  have h : ∑ z ∈ U, F (Function.update z.1 i z.2) = ∑ z ∈ U, F z.1 :=
    sum_nbij' swap swap hs hs he he (fun _ _ => rfl)
  unfold U at h
  rw [sum_product,sum_product] at h
  unfold avgAt
  rw [← sum_div,h]
  simp only [sum_const,card_range,nsmul_eq_mul,← mul_sum]
  have hp : (k:ℝ) ≠ 0 := by positivity
  field_simp

lemma orthogonal (hk : 2 ≤ k) (hs : ∀ i ∈ s, 1 ≤ i ∧ i ≤ N)
    (hg : ∀ i ∈ s, Stable i G) (F : Test) :
    ∑ c ∈ words k N, centred k s F c * G c = 0 := by
  have h : ∑ c ∈ words k N, average k s F c * G c = ∑ c ∈ words k N, F c * G c := by
    induction s generalizing F with
    | nil => rfl
    | cons i s ih =>
      obtain ⟨hi,hi'⟩ := hs i (by simp)
      rw [average,ih (fun j hj => hs j (by simp [hj])) (fun j hj => hg j (by simp [hj]))]
      refine Eq.trans ?_ (avg_total hk hi hi' (fun c => F c * G c))
      apply sum_congr rfl
      intro c _
      simp only [avgAt,div_mul_eq_mul_div,sum_mul]
      congr 1
      exact sum_congr rfl fun j _ => by rw [hg i (by simp) _ c (change_one c i j)]
  simp only [centred,sub_mul,sum_sub_distrib,h,sub_self]

lemma avg_bounded (hk : 2 ≤ k) (hf : ∀ c, |F c| ≤ 1) (s : List ℕ) :
    ∀ c, |average k s F c| ≤ 1 := by
  induction s generalizing F with
  | nil => exact hf
  | cons i s ih =>
    rw [average]
    apply ih
    intro c
    have hp : (0:ℝ) < k := by linarith [one_lt' hk]
    rw [avgAt,abs_div,abs_of_pos hp,div_le_iff₀ hp]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun j _ => hf
      (Function.update c i j))).trans (by simp))

lemma centre_bound (hk : 2 ≤ k) (hf : ∀ c, |F c| ≤ 1) (s : List ℕ) (c : Row) :
    |centred k s F c| ≤ 2 := by
  unfold centred
  exact (abs_sub _ _).trans (by linarith [hf c, avg_bounded hk hf s c])

def Shifts (b : ℕ) (s : List ℕ) (D : Row → ℕ) : Prop :=
  ∀ i ∈ s, ∀ c d, Apart c d i → d i = 0 → D c ≡ D d + c i [MOD b]

lemma mixed_test {g : ℕ → ℝ} {D : Row → ℕ} {ε : ℝ}
    (hg : Centred b g) (hs : s.Nodup) (hd : Shifts b s D)
    (hf : ∀ i ∈ s, Stable i F) (hb : ∀ c, |F c| ≤ 1)
    (he : Bounded ε (mix k g s.length)) (c : Row) :
    |average k s (fun d => F d * g (D d)) c| ≤ ε := by
  induction s generalizing g D with
  | nil =>
    rw [average,abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hb c)).trans (he (D c))
  | cons i s ih =>
    let E := fun d : Row => D (Function.update d i 0)
    have ha : avgAt k i (fun d => F d * g (D d)) = fun d => F d * smooth k g (E d) := by
      funext d
      rw [avgAt,smooth,← mul_div_assoc,mul_sum]
      congr 1
      apply sum_congr rfl
      intro j _
      rw [hf i (by simp) _ d (change_one d i j)]
      have hu := hd i (by simp) (Function.update d i j) (Function.update d i 0)
        (fun l hl => by rw [Function.update_of_ne hl,Function.update_of_ne hl])
        (Function.update_self _ _ _)
      rw [Function.update_self] at hu
      rw [hg.periodic _ _ hu]
    have hd' : Shifts b s E := by
      intro j hj d e h h₀
      have hne : j ≠ i := by rintro rfl;exact (List.nodup_cons.mp hs).1 hj
      have ht := hd j (by simp [hj]) _ _ (h.write i 0)
        (by rw [Function.update_of_ne hne,h₀])
      rwa [Function.update_of_ne hne] at ht
    rw [average,ha]
    rw [List.length_cons,mix_right] at he
    exact ih (hg.smooth k) (List.nodup_cons.mp hs).2 hd' (fun j hj => hf j (by simp [hj])) he

end
end NormalLambert
