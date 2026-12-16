module

public import PrimeWords.Words

@[expose] public section
noncomputable section
namespace PrimeWords
open Finset


variable {α ι : Type} {χ : ℕ → Option α} {n k j : ℕ}
    {l : List (ℕ × α)} {a : α} {w : List α}

theorem Tagged.split (h : Tagged n k ((j,a)::l) w) :
    ∃ m v, (m = n ∨ (k = j ∧ m = n+1)) ∧ Tagged n k l v ∧
      w = List.replicate m a ++ v := by
  cases h with
  | cons _ _ m hm hv => exact ⟨_,_,hm,hv,rfl⟩

def portion (T : ι → Finset ℕ) (i : ι) (G : Finset ι) (f : ℕ → ℕ) (k : ℕ) :=
  (G.biUnion T) ∪ ((T i).filter fun p => f p = k)

def Available (χ : ℕ → Option α) (T : ι → Finset ℕ) (l : List (ℕ × α)) :=
  ∀ (i : ι) (G : ℕ → Finset ι) (K : ℕ) (w : ℕ → List α), (∀ k, i ∉ G k) →
    (∀ k, 0 < k → k ≤ K → Tagged #(G k) k l (w k)) →
      ∃ f : ℕ → ℕ, (∀ p, f p ≤ K) ∧
        ∀ k, 0 < k → k ≤ K → word χ (portion T i (G k) f k) = w k

theorem Available.nil (χ : ℕ → Option α) : Available χ (fun _ : ι => ∅) [] := by
  intro i G K w _ h
  refine ⟨fun _ => 0,fun _ => Nat.zero_le _,fun k hk hu => ?_⟩
  have he : w k = [] := by
    have hw := h k hk hu
    generalize w k = v at *
    cases hw; rfl
  simp [he,word,portion]

variable {T : ι → Finset ℕ} {g : ι → ℕ}

theorem front (hi : Function.Injective g) (hc : ∀ i, χ (g i) = some a)
    {G : Finset ι} {i : ι} (hn : i ∉ G) {m : ℕ} (F : ℕ → ℕ)
    (hh : F (g i) = k ↔ m = #G + 1) (hm : m = #G ∨ m = #G + 1) :
    word χ (portion (fun j => {g j}) i G F k) = List.replicate m a := by
  have he : G.biUnion (fun j => {g j}) = G.image g := by ext; simp [eq_comm]
  unfold portion
  rw [he]
  by_cases h : F (g i) = k
  · have ng : g i ∉ G.image g := by simpa [mem_image,hi.eq_iff] using hn
    rw [filter_singleton,ite_eq_left h,union_singleton,hh.mp h]
    have hc' : ∀ p ∈ insert (g i) (G.image g), χ p = some a := by
      intro p hp
      rcases mem_insert.mp hp with rfl|hh
      · exact hc _
      obtain ⟨v,_,rfl⟩ := mem_image.mp hh
      exact hc _
    rw [word_constant hc',card_insert_of_notMem ng,card_image_of_injective _ hi]
  have ht : m = #G := hm.resolve_right (mt hh.mpr h)
  rw [filter_singleton,ite_eq_right h,union_empty,ht]
  have hu : ∀ p ∈ G.image g, χ p = some a := by
    intro p hp
    obtain ⟨v,_,rfl⟩ := mem_image.mp hp
    exact hc _
  rw [word_constant hu,card_image_of_injective _ hi]

theorem Available.cons (H : Available χ T l) (j : ℕ)
    (hi : Function.Injective g) (hc : ∀ i, χ (g i) = some a)
    (sep : ∀ i b, ∀ p ∈ T b, g i < p) :
    Available χ (fun i => {g i} ∪ T i) ((j,a)::l) := by
  classical
  intro i G K w hn h
  choose! m v hm hv hw using fun k hk hu => (h k hk hu).split
  obtain ⟨f,hf,he⟩ := H i G K v hn hv
  let b := if j ≤ K ∧ m j = #(G j)+1 then j else 0
  let F := fun p => if p = g i then b else f p
  have ht (p) (hp : p ∈ T i) : F p = f p := ite_eq_right (sep i _ p hp).ne'
  refine ⟨F,fun p => ?_,?_⟩
  · unfold F b
    split_ifs <;> first | omega | exact hf _
  intro k hk hu
  have eq : F (g i) = k ↔ m k = #(G k) + 1 := by
    simp only [F,ite_true,b]
    by_cases hkj : k = j
    · subst k; simp only [hu,true_and];split <;> omega
    have hn : m k ≠ #(G k)+1 := by rcases hm k hk hu with h|h <;> grind
    split <;> omega
  have hm' : m k = #(G k) ∨ m k = #(G k)+1 :=
    (hm k hk hu).imp_right And.right
  have hp : portion (fun i => {g i} ∪ T i) i (G k) F k =
      portion (fun i => {g i}) i (G k) F k ∪ portion T i (G k) f k := by
    unfold portion
    rw [biUnion_union,filter_union,filter_congr (s:=T i)
      (p:=fun p => F p = k) (q:=fun p => f p = k) (by
        intro p hp;rw [ht p hp])]
    ac_rfl
  have bef : Before (portion (fun i => {g i}) i (G k) F k) (portion T i (G k) f k) := by
    intro p hp q hq
    have pe : ∃ b, p = g b := by
      rcases mem_union.mp hp with ha|ha
      · obtain ⟨u,_,e⟩ := mem_biUnion.mp ha
        exact ⟨u,mem_singleton.mp e⟩
      exact ⟨i,mem_singleton.mp (mem_filter.mp ha).1⟩
    obtain ⟨u,rfl⟩ := pe
    rcases mem_union.mp hq with ha|ha
    · obtain ⟨v,_,e⟩ := mem_biUnion.mp ha
      exact sep _ v q e
    exact sep _ i q (mem_filter.mp ha).1
  rw [hp,word_join _ bef,front hi hc (hn k) F eq hm',he k hk hu,hw k hk hu]


/-- Supply the layout with distinct primes in consecutive monochromatic blocks. -/
theorem layout (r : Rich χ) (ι : Type) [Fintype ι] (l : List (ℕ × α)) (D : ℕ) :
    ∃ T : ι → Finset ℕ, Available χ T l ∧ (∀ i, #(T i) = l.length) ∧
      (∀ i, ∀ p ∈ T i, D < p ∧ p.Prime) ∧
      (∀ i j, ∀ p ∈ T i, p ∈ T j → i = j) := by
  induction l generalizing D with
  | nil => exact ⟨fun _ => ∅,.nil _,by simp,by simp,by simp⟩
  | cons x l ih =>
    obtain ⟨g,inj,b⟩ := r.batch ι D x.2
    let N := D + univ.sup g
    obtain ⟨T,H,ht,p,d⟩ := ih N
    have sep (i j : ι) (q) (hq : q ∈ T j) : g i < q := by
      have ub : g i ≤ univ.sup g := le_sup (mem_univ i)
      have hh := (p j q hq).1
      unfold N at hh
      omega
    refine ⟨fun i => {g i} ∪ T i,H.cons x.1 inj (fun i => (b i).2.2) sep,?_,?_,?_⟩
    · intro i
      have h : g i ∉ T i := fun he => (sep i i _ he).false
      dsimp only
      rw [singleton_union,card_insert_of_notMem h,ht,List.length_cons]
    · intro i q hq
      rcases mem_union.mp hq with he|he
      · rw [mem_singleton.mp he]
        exact ⟨(b i).1,(b i).2.1⟩
      exact ⟨(Nat.le_add_right _ _).trans_lt (p i q he).1,(p i q he).2⟩
    intro i j q hi hj
    rcases mem_union.mp hi with h₁|h₁ <;> rcases mem_union.mp hj with h₂|h₂
    · exact inj ((mem_singleton.mp h₁).symm.trans (mem_singleton.mp h₂))
    · exact ((sep i j q h₂).ne (mem_singleton.mp h₁).symm).elim
    · exact ((sep j i q h₁).ne (mem_singleton.mp h₂).symm).elim
    exact d i j q h₁ h₂

end PrimeWords
