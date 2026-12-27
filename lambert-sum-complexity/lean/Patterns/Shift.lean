module

public import Patterns.Witness
public import Patterns.Sifting
public import Patterns.Radix

@[expose] public section

/- Adapted from C. M. Hong (26 December 2026), Erdős Problem 257,
   Growing Prime-Factor Bounds with a Small Radix. Lean certificate,
   https://doi.org/10.5281/zenodo.25645461 (CC BY 4.0).
   Ported from Lean 4.29 to 4.36 and regrouped by topic. -/

/- Separation257 -/
open Finset E257.Branch
namespace E257.SmallRadix
/- Natural-number evaluation in descending stage order. The third
   exponent is zero at every position of a code for the reduced alphabet. -/
def value (a d : ℕ → ℕ) : ℕ → Word → ℕ
  | 0, _ => 1
  | _+1, [] => 1
  | k+1, (r,t,_)::xs => a k ^ r * d k ^ t * value a d k xs

theorem split {x : Word} {k w : ℕ} (hx : x ∈ codes 1 (k+1) w) :
    ∃ u ≤ w, ∃ y ∈ codes 1 k (w+u), x = (w-u,u,0)::y := by
  rw [codes] at hx
  obtain ⟨u,hu,hu'⟩ := mem_biUnion.mp hx
  obtain ⟨⟨v,y⟩,hy,rfl⟩ := mem_image.mp hu'
  simp only [mem_product,mem_range] at hy hu
  have : v = 0 := by simpa using hy.1
  subst v
  exact ⟨u,by omega,y,hy.2,rfl⟩

variable {a d : ℕ → ℕ}

theorem evaluate_product {k w w' : ℕ} {x y : Word}
    (hx : x ∈ codes 1 k w) (hy : y ∈ codes 1 k w') :
    value a d k (times x y) = value a d k x * value a d k y := by
  induction k generalizing w w' x y with
  | zero => simp [value]
  | succ k ih =>
    obtain ⟨u,_,xs,hxs,rfl⟩ := split hx
    obtain ⟨v,_,ys,hys,rfl⟩ := split hy
    change value a d (k+1) ((w-u+(w'-v),u+v,0)::times xs ys) = _
    rw [value,value,value,ih hxs hys,pow_add,pow_add]
    ring

theorem magnitude {A k w : ℕ} {x : Word} (hx : x ∈ codes 1 k w)
    (hA : 1 ≤ A) (ha : ∀ i < k, 1 ≤ a i ∧ a i ≤ A)
    (hd : ∀ i < k, 1 ≤ d i ∧ d i ≤ A) :
    1 ≤ value a d k x ∧ value a d k x ≤ A ^ ((2^k-1)*w) := by
  induction k generalizing w x with
  | zero => simp [value]
  | succ k ih =>
    obtain ⟨u,hu,xs,hy,rfl⟩ := split hx
    obtain ⟨h0,h1⟩ := ih hy (fun i hi => ha i (by omega)) (fun i hi => hd i (by omega))
    obtain ⟨ha1,ha2⟩ := ha k (by omega)
    obtain ⟨hd1,hd2⟩ := hd k (by omega)
    rw [value]
    constructor
    · exact Nat.mul_pos (Nat.mul_pos (Nat.pow_pos ha1) (Nat.pow_pos hd1)) h0
    · refine (Nat.mul_le_mul (Nat.mul_le_mul (Nat.pow_le_pow_left ha2 (w-u))
        (Nat.pow_le_pow_left hd2 u)) h1).trans ?_
      rw [← pow_add,← pow_add,Nat.sub_add_cancel hu,pow_succ]
      apply Nat.pow_le_pow_right hA
      have h : 1 ≤ (2:ℕ)^k := Nat.one_le_pow _ _ (by decide)
      calc
        _ ≤ w + (2^k-1)*(w+w) := Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
        _ = _ := by rw [mul_add,← add_assoc,← one_add_mul,
                          Nat.add_sub_of_le h,← add_mul]; congr 1; omega

theorem head_gap {w u v A D X Y L : ℕ} (hu : u < v) (hv : v ≤ w) (hx : 1 ≤ X)
    (h : D * (L * Y) ≤ A) (hd : D ≤ A) :
    L * (A^(w-v) * D^v * Y) ≤ A^(w-u) * D^u * X := by
  have hg : D^(v-u) * (L*Y) ≤ A^(v-u) := by
    rw [show v-u = v-u-1+1 by omega,pow_succ,pow_succ,mul_assoc]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hd _) h
  calc
    _ = A^(w-v) * D^u * (D^(v-u) * (L*Y)) := by
      rw [show D^v = D^u * D^(v-u) by rw [← pow_add,Nat.add_sub_of_le hu.le]]
      ring
    _ ≤ A^(w-v) * D^u * A^(v-u) := Nat.mul_le_mul_left _ hg
    _ = A^(w-u)*D^u := by
      rw [mul_right_comm,← pow_add,show w-v+(v-u)=w-u by omega]
    _ ≤ _ := Nat.le_mul_of_pos_right _ hx

/-- The prior-symbol scale and the required offset at each level.
    Stage i+1 in the manuscript has zero-based index i in this statement. -/
structure Spaced (a d B : ℕ → ℕ) (s L : ℕ) : Prop where
  base : 1 ≤ L
  size : ∀ i < s, 1 ≤ B i
  first : ∀ i < s, 1 ≤ d i
  top : ∀ i < s, d i * (L * B i ^ (2^(s+1))) ≤ a i
  old : ∀ i < s, ∀ j < i, 1 ≤ a j ∧ a j ≤ B i ∧ 1 ≤ d j ∧ d j ≤ B i

theorem separated {B : ℕ → ℕ} {s L k w : ℕ} (h : Spaced a d B s L)
    (hk : k ≤ s) (hw : 2^k*w ≤ 2^(s+1)) {x y : Word}
    (hx : x ∈ codes 1 k w) (hy : y ∈ codes 1 k w) (hne : x ≠ y) :
    L * value a d k x ≤ value a d k y ∨ L * value a d k y ≤ value a d k x := by
  induction k generalizing w x y with
  | zero => simp [codes] at hx hy; exact (hne (hx.trans hy.symm)).elim
  | succ k ih =>
    obtain ⟨u,hu,xs,hxs,rfl⟩ := split hx
    obtain ⟨v,hv,ys,hys,rfl⟩ := split hy
    have bound {t : ℕ} (ht : t ≤ w) : 2^k * (w+t) ≤ 2^(s+1) := by
      rw [pow_succ,mul_assoc,two_mul] at hw
      exact (Nat.mul_le_mul_left _ (Nat.add_le_add_left ht _)).trans hw
    have h0 := h.size k hk
    have gap {t : ℕ} (ht : t ≤ w) {z : Word} (hz : z ∈ codes 1 k (w+t)) :
        1 ≤ value a d k z ∧ d k * (L * value a d k z) ≤ a k := by
      obtain ⟨hz1,hz2⟩ := magnitude (a:=a) (d:=d) hz h0
        (fun i hi => ⟨(h.old k hk i hi).1,(h.old k hk i hi).2.1⟩)
        (fun i hi => (h.old k hk i hi).2.2)
      have e := (Nat.mul_le_mul_right (w+t) (Nat.sub_le (2^k) 1)).trans (bound ht)
      exact ⟨hz1,(Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (hz2.trans (Nat.pow_le_pow_right h0 e)))).trans (h.top k hk)⟩
    obtain ⟨hx1,hx2⟩ := gap hu hxs
    obtain ⟨hy1,hy2⟩ := gap hv hys
    have hda : d k ≤ a k :=
      (Nat.le_mul_of_pos_right _ (Nat.mul_pos h.base hx1)).trans hx2
    rw [value,value]
    rcases lt_trichotomy u v with huv|rfl|hvu
    · exact Or.inr (head_gap huv hv hx1 hy2 hda)
    · have hn : xs ≠ ys := by intro he; subst ys; contradiction
      rw [mul_left_comm L, mul_left_comm L (_ * _) (value a d k ys)]
      exact (ih (by omega) (bound hu) hxs hys hn).imp
        (Nat.mul_le_mul_left _) (Nat.mul_le_mul_left _)
    · exact Or.inl (head_gap hvu hu hy1 hx2 hda)

theorem single_gap {B : ℕ → ℕ} {s L k : ℕ} (h : Spaced a d B s L) (hk : k ≤ s)
    {x y : Word} (hx : x ∈ mono 1 k) (hy : y ∈ mono 1 k) (hne : x ≠ y) :
    L * value a d k x ≤ value a d k y ∨ L * value a d k y ≤ value a d k x := by
  apply separated h hk _ (encode _ _ hx) (encode _ _ hy) hne
  rw [mul_one]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem product_gap {B : ℕ → ℕ} {s L k : ℕ} (h : Spaced a d B s L) (hk : k ≤ s)
    {x y z t : Word} (hx : x ∈ mono 1 k) (hy : y ∈ mono 1 k)
    (hz : z ∈ mono 1 k) (ht : t ∈ mono 1 k) (hne : times x y ≠ times z t) :
    L * (value a d k x * value a d k y) ≤ value a d k z * value a d k t ∨
    L * (value a d k z * value a d k t) ≤ value a d k x * value a d k y := by
  have hw : 2^k * (1+1) ≤ (2:ℕ)^(s+1) := by
    rw [pow_succ]
    exact Nat.mul_le_mul_right 2 (Nat.pow_le_pow_right (by decide) hk)
  have hx' := encode _ _ hx
  have hy' := encode _ _ hy
  have hz' := encode _ _ hz
  have ht' := encode _ _ ht
  rw [← evaluate_product hx' hy', ← evaluate_product hz' ht']
  exact separated h hk hw (multiply hx' hy') (multiply hz' ht') hne

theorem offset_gap {A D L C n m : ℕ} (hL : L ≤ A) (hA : 1 ≤ A)
    (he : n+1 ≤ m) (hc : A^m ≤ C) :
    D * (L * A^n) ≤ 1+D*C := by
  have h : L * A^n ≤ C := by
    refine (Nat.mul_le_mul_right _ hL).trans ?_
    rw [← pow_succ']
    exact (Nat.pow_le_pow_right hA he).trans hc
  exact (Nat.mul_le_mul_left D h).trans (Nat.le_add_left _ _)
end E257.SmallRadix

/- SymbolStep257 -/
namespace E257.Box
open Finset Branch SmallRadix
open scoped Classical
noncomputable section
variable {k s Λ A A' α Δ B : ℕ} {S : Finset ℕ}

def advance (S : Finset ℕ) (B α Δ : ℕ) :=
  S.image (fun x => α*x) ∪ ((insert B S) ×ˢ (insert B S)).image (fun p => Δ*(p.1*p.2))

def seen (a d : ℕ → ℕ) (k : ℕ) := (mono 1 k).image (value a d k)

theorem stable_value {a d a' d' : ℕ → ℕ} (ha : ∀ i < k, a' i = a i)
    (hd : ∀ i < k, d' i = d i) (w : Word) : value a' d' k w = value a d k w := by
  induction k generalizing w with
  | zero => rfl
  | succ k ih =>
    rcases w with _|⟨⟨x,y,z⟩,t⟩
    · rfl
    rw [value,value,ha k (by omega),hd k (by omega),
      ih (fun i hi => ha i (by omega)) (fun i hi => hd i (by omega))]

theorem next_seen {a d : ℕ → ℕ} (h : insert B S ⊆ seen a d k) :
    insert (a k*B) (advance S B (a k) (d k)) ⊆ seen a d (k+1) := by
  have hl (x) (hx : x ∈ insert B S) : a k*x ∈ seen a d (k+1) := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp (h hx)
    refine mem_image.mpr ⟨(1,0,0)::u,?_,by simp [value]⟩
    rw [mono]
    exact mem_union_left _ (mem_image.mpr ⟨u,hu,rfl⟩)
  intro x hx
  rcases mem_insert.mp hx with rfl|hx
  · exact hl _ (mem_insert_self _ _)
  rcases mem_union.mp hx with h1|h2
  · obtain ⟨y,hy,rfl⟩ := mem_image.mp h1
    exact hl _ (mem_insert_of_mem hy)
  obtain ⟨⟨y,z⟩,hyz,rfl⟩ := mem_image.mp h2
  obtain ⟨hy,hz⟩ := mem_product.mp hyz
  change y ∈ _ at hy
  change z ∈ _ at hz
  obtain ⟨u,hu,rfl⟩ := mem_image.mp (h hy)
  obtain ⟨v,hv,rfl⟩ := mem_image.mp (h hz)
  refine mem_image.mpr ⟨(0,1,0)::times u v,?_,?_⟩
  · rw [mono]
    exact mem_union_right _ (mem_image.mpr ⟨(0,u,v),mem_product.mpr
      ⟨mem_range.mpr (by simp),mem_product.mpr ⟨hu,hv⟩⟩,rfl⟩)
  · simp only [value,pow_zero,pow_one,one_mul,
      evaluate_product (encode _ _ hu) (encode _ _ hv)]

structure History (a d b : ℕ → ℕ) (s Λ k A : ℕ) : Prop where
  positive : 1 < Λ
  size : ∀ i < k, 1 ≤ b i
  alpha : ∀ i < k, 1 ≤ a i ∧ a i ≤ A
  delta : ∀ i < k, 1 ≤ d i ∧ d i ≤ A
  gap : ∀ i < k, d i * (Λ * b i^(2^(s+1))) ≤ a i
  old : ∀ i < k, ∀ j < i, 1 ≤ a j ∧ a j ≤ b i ∧ 1 ≤ d j ∧ d j ≤ b i

variable {a d b : ℕ → ℕ}
theorem History.spacing (h : History a d b s Λ k A) (hk : k ≤ s) :
    Spaced a d b k Λ := by
  refine ⟨h.positive.le,h.size,fun i hi => (h.delta i hi).1,?_,h.old⟩
  intro i hi
  refine le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)) (h.gap i hi)
  exact Nat.pow_le_pow_right (h.size i hi)
    (Nat.pow_le_pow_right (by decide) (by omega))

def extend (a : ℕ → ℕ) (k α i : ℕ) := if i < k then a i else α

theorem History.append (h : History a d b s Λ k A)
    (hA : 1 ≤ A) (hA' : A ≤ A') (ha : 1 ≤ α) (ha' : α ≤ A')
    (hd : 1 ≤ Δ) (hd' : Δ ≤ A') (ht : Δ * (Λ * A^(2^(s+1))) ≤ α) :
    History (extend a k α) (extend d k Δ) (extend b k A) s Λ (k+1) A' := by
  refine ⟨h.positive,?_,?_,?_,?_,?_⟩
  · intro i hi
    by_cases he : i < k
    · simpa [extend,he] using h.size i he
    · simpa [extend,he] using hA
  · intro i _
    unfold extend
    split
    · rename_i he; exact ⟨(h.alpha i he).1,(h.alpha i he).2.trans hA'⟩
    exact ⟨ha,ha'⟩
  · intro i _
    unfold extend
    split
    · rename_i he; exact ⟨(h.delta i he).1,(h.delta i he).2.trans hA'⟩
    exact ⟨hd,hd'⟩
  · intro i _
    by_cases he : i < k
    · simpa [extend,he] using h.gap i he
    · simpa [extend,he] using ht
  · intro i hi j hj
    have hj' : j < k := by omega
    by_cases he : i < k
    · simpa [extend,he,hj'] using h.old i he j hj
    · simp only [extend,ite_eq_left hj',ite_eq_right he]
      exact ⟨(h.alpha j hj').1,(h.alpha j hj').2,h.delta j hj'⟩
end
end E257.Box

/- Frame257 -/
namespace E257.Box
open Finset Branch SmallRadix
open scoped Classical
noncomputable section
variable {k s Λ A A' α Δ B W : ℕ} {S : Finset ℕ}

structure Frame (s Λ k A B : ℕ) (S : Finset ℕ) : Prop where
  positive : 1 ≤ B
  max : B ≤ A
  lesser : ∀ x ∈ S, 0 < x ∧ x < B
  codes : ∃ a d b, History a d b s Λ k A ∧ insert B S ⊆ seen a d k

theorem first_frame (hl : 1 < Λ) (ha : 1 ≤ A) (s : ℕ) : Frame s Λ 0 A 1 ∅ := by
  refine ⟨le_rfl,ha,by simp,fun _ => 0,fun _ => 0,fun _ => 0,?_,?_⟩
  · exact ⟨hl,by simp,by simp,by simp,by simp,by simp⟩
  · simp [seen,mono,value]

theorem Frame.next (h : Frame s Λ k A B S) (hA : A ≤ A') (hd : 1 ≤ Δ) (hd' : Δ ≤ A')
    (ht : Δ*(Λ*A^(2^(s+1))) ≤ α) (hb : α*B ≤ A') :
    Frame s Λ (k+1) A' (α*B) (advance S B α Δ) := by
  obtain ⟨a,d,b,hist,hs⟩ := h.codes
  have ha : 1 ≤ A := h.positive.trans h.max
  have hB : 0 < B := h.positive
  have hlt : Δ*B < α := by
    have hle : B ≤ A^(2^(s+1)) :=
      h.max.trans (Nat.le_self_pow (by positivity) _)
    have hlt : B < Λ*A^(2^(s+1)) :=
      hle.trans_lt (by nlinarith [hist.positive])
    exact (Nat.mul_lt_mul_of_pos_left hlt hd).trans_le ht
  have hp : 1 ≤ α := lt_of_le_of_lt (Nat.zero_le _) hlt
  have ha' : α ≤ A' := (Nat.le_mul_of_pos_right _ hB).trans hb
  refine ⟨Nat.mul_pos hp hB,hb,?_,extend a k α,extend d k Δ,extend b k A,
    hist.append ha hA hp ha' hd hd' ht,?_⟩
  · intro x hx
    rcases mem_union.mp hx with h1|h2
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h1
      exact ⟨Nat.mul_pos hp (h.lesser y hy).1,Nat.mul_lt_mul_of_pos_left (h.lesser y hy).2 hp⟩
    obtain ⟨⟨y,z⟩,hyz,rfl⟩ := mem_image.mp h2
    have le (u : ℕ) (hu : u ∈ insert B S) : 0 < u ∧ u ≤ B := by
      rcases mem_insert.mp hu with rfl|hu
      · exact ⟨hB,le_rfl⟩
      · exact ⟨(h.lesser u hu).1,(h.lesser u hu).2.le⟩
    obtain ⟨hy,hz⟩ := mem_product.mp hyz
    obtain ⟨hy1,hy2⟩ := le y hy
    obtain ⟨hz1,hz2⟩ := le z hz
    refine ⟨Nat.mul_pos hd (Nat.mul_pos hy1 hz1),?_⟩
    have h2 := Nat.mul_lt_mul_of_pos_right hlt hB
    rw [mul_assoc] at h2
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul hy2 hz2)).trans_lt h2
  · have hh : insert B S ⊆ seen (extend a k α) (extend d k Δ) k := by
      intro x hx
      obtain ⟨u,hu,rfl⟩ := mem_image.mp (hs hx)
      exact mem_image.mpr ⟨u,hu,stable_value (fun i hi => ite_eq_left hi) (fun i hi => ite_eq_left hi) u⟩
    simpa only [show extend a k α k = α by simp [extend],
      show extend d k Δ k = Δ by simp [extend]] using next_seen hh

def gen (S : Finset ℕ) (i : ↥S) : ℤ := i.val

theorem Frame.count (h : Frame s Λ k A B S) :
    Fintype.card ↥S+1 ≤ (mono 1 k).card := by
  obtain ⟨a,d,_,_,hs⟩ := h.codes
  have hb : B ∉ S := fun hB => (h.lesser B hB).2.false
  have h1 := card_le_card hs
  rw [card_insert_of_notMem hb] at h1
  rw [Fintype.card_coe]
  exact h1.trans card_image_le

theorem Frame.basis (h : Frame s Λ k A B S) (hk : k ≤ s) :
    Basis (gen S) B Λ := by
  obtain ⟨a,d,b,hist,hs⟩ := h.codes
  let f : Option ↥S → ℕ := fun i => i.elim B Subtype.val
  have hpos : ∀ i, 0 < f i := by
    rintro (_|i)
    · exact h.positive
    exact (h.lesser _ i.property).1
  have hmem : ∀ i, f i ∈ seen a d k := by
    rintro (_|i)
    · exact hs (mem_insert_self _ _)
    exact hs (mem_insert_of_mem i.property)
  have hinj : Function.Injective f := by
    rintro (_|i) (_|j) he
    · rfl
    · exact ((h.lesser _ j.property).2.ne he.symm).elim
    · exact ((h.lesser _ i.property).2.ne he).elim
    · exact congrArg some (Subtype.ext he)
  have he (i) : extra (B:ℤ) (gen S) i = ↑(f i) := by cases i <;> rfl
  have gap (i j) (hne : i ≠ j) (hle : f i ≤ f j) : Λ*f i ≤ f j := by
    obtain ⟨u,hu,hu'⟩ := mem_image.mp (hmem i)
    obtain ⟨v,hv,hv'⟩ := mem_image.mp (hmem j)
    have huv : u ≠ v := fun e => hne (hinj (hu'.symm.trans ((congrArg _ e).trans hv')))
    have hg := single_gap (hist.spacing hk) le_rfl hu hv huv
    rw [hu',hv'] at hg
    exact hg.resolve_right (by nlinarith [hpos j,hist.positive])
  refine ⟨⟨fun i => ?_,fun i j hne hle => ?_⟩,fun i => ?_⟩
  · rw [he]; exact_mod_cast hpos i
  · rw [he,he] at hle ⊢
    exact_mod_cast gap i j hne (by exact_mod_cast hle)
  · unfold gen
    have h1 : Λ*i.val ≤ B := gap (some i) none (by simp) (h.lesser _ i.property).2.le
    exact_mod_cast h1
end
end E257.Box

/- LinearBox257 -/
namespace E257.Box
open Finset
open scoped Classical
noncomputable section
variable {ι : Type*} [Fintype ι] {S : Finset ℕ} {x y : ℤ} {m n B R α Δ : ℕ}

def Fits (S : Finset ℕ) (x : ℤ) (R : ℕ) := ∃ v : ↥S → ℤ, error v R ∧ x = dot (gen S) v

theorem Fits.mono (h : Fits S x m) (hm : m ≤ n) : Fits S x n := by
  obtain ⟨v,hv,he⟩ := h
  exact ⟨v,fun i => (hv i).trans (by exact_mod_cast hm),he⟩

theorem Fits.basis (hb : B ∈ S) (hx : |x| ≤ (R:ℤ)) : Fits S (B*x) R := by
  let b : ↥S := ⟨B,hb⟩
  refine ⟨fun i => if b = i then x else 0,?_,?_⟩
  · intro i
    dsimp only
    split
    · exact hx
    · simp
  · simp [dot,mul_ite,gen,b]

theorem Fits.add (h : Fits S x m) (h' : Fits S y n) : Fits S (x+y) (m+n) := by
  obtain ⟨v,hv,rfl⟩ := h
  obtain ⟨w,hw,rfl⟩ := h'
  refine ⟨fun i => v i+w i,fun i => ?_,?_⟩
  · rw [Nat.cast_add]; exact (abs_add_le _ _).trans (add_le_add (hv i) (hw i))
  · simp only [dot,mul_add,sum_add_distrib]

theorem Fits.scale (h : Fits S x m) (hy : |y| ≤ (n:ℤ)) : Fits S (y*x) (n*m) := by
  obtain ⟨v,hv,rfl⟩ := h
  refine ⟨fun i => y*v i,fun i => ?_,?_⟩
  · rw [Nat.cast_mul,abs_mul]
    exact mul_le_mul hy (hv _) (abs_nonneg _) (by positivity)
  · unfold dot
    rw [mul_sum]
    exact sum_congr rfl fun i _ => by ring

theorem Fits.sum {f : ι → ℤ} (h : ∀ i, Fits S (f i) R) :
    Fits S (∑ i, f i) (Fintype.card ι * R) := by
  unfold Fits at h
  choose v hv he using h
  refine ⟨fun j => ∑ i, v i j,fun j => ?_,?_⟩
  · refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum
      (g:=fun _ => (R:ℤ)) fun i _ => hv i j) ?_)
    rw [sum_const,card_univ,nsmul_eq_mul,Nat.cast_mul]
  · simp_rw [he,dot]
    simp only [mul_sum]
    rw [sum_comm]

theorem Fits.lift (h : Fits S x R) (B α Δ : ℕ) :
    Fits (advance S B α Δ) (α*x) (Fintype.card ↥S*R) := by
  obtain ⟨v,hv,rfl⟩ := h
  rw [dot,mul_sum]
  apply Fits.sum
  intro i
  have hi : α*i.val ∈ advance S B α Δ :=
    mem_union_left _ (mem_image_of_mem _ i.property)
  rw [← mul_assoc]
  simpa only [Nat.cast_mul,gen] using Fits.basis hi (hv i)

def allGen (S : Finset ℕ) (B : ℕ) := extra (B:ℤ) (gen S)
def index (S : Finset ℕ) (B : ℕ) : Option ↥S → ℕ := fun i => i.elim B Subtype.val

theorem index_mem (S : Finset ℕ) (B : ℕ) (i : Option ↥S) : index S B i ∈ insert B S := by
  cases i with
  | none => exact mem_insert_self _ _
  | some j => exact mem_insert_of_mem j.property

theorem index_cast (S : Finset ℕ) (B : ℕ) (i : Option ↥S) :
    (index S B i:ℤ) = allGen S B i := by cases i <;> rfl

theorem Fits.quad (S : Finset ℕ) (B α Δ : ℕ) {v w : Option ↥S → ℤ}
    (hv : error v m) (hw : error w n) :
    Fits (advance S B α Δ) (Δ*(dot (allGen S B) v * dot (allGen S B) w))
      ((Fintype.card ↥S+1)*((Fintype.card ↥S+1)*(m*n))) := by
  unfold dot
  rw [sum_mul,mul_sum,← Fintype.card_option]
  apply Fits.sum
  intro i
  rw [mul_sum,mul_sum]
  apply Fits.sum
  intro j
  have h : Δ*(index S B i*index S B j) ∈ advance S B α Δ :=
    mem_union_right _ (mem_image.mpr ⟨(index S B i,index S B j),mem_product.mpr
      ⟨index_mem S B i,index_mem S B j⟩,rfl⟩)
  have h1 : |v i*w j| ≤ ((m*n:ℕ):ℤ) := by
    rw [abs_mul,Nat.cast_mul]
    exact mul_le_mul (hv i) (hw j) (abs_nonneg _) (by positivity)
  have h2 := Fits.basis h h1
  rw [Nat.cast_mul,Nat.cast_mul,index_cast,index_cast] at h2
  convert h2 using 1
  ring
end
end E257.Box

/- Propagate257 -/
namespace E257.Box
open Finset
open scoped Classical
noncomputable section
variable {S : Finset ℕ} {K j m B R α Δ : ℕ} {h : ℤ}
def digitBound (K m : ℕ) := 10*(K+1)*(m+1)
def termBound (K m d : ℕ) := (d+1)*((d+1)*(digitBound K m * digitBound K m))
def nextRadius (K m d R : ℕ) := d*R + places K * (Q K m ^ places K * termBound K m d)

theorem one_term (hj : j ≤ K) (hm : R ≤ m)
    {v : ↥S → ℤ} (hv : error v R)
    {s : StringAt ↥S K} (hs : s ∈ strings ↥S K m)
    (p : Place K) (B α Δ : ℕ) :
    Fits (advance S B α Δ)
      (Δ*project K B (j*(B:ℤ)+dot (gen S) v) (gen S) (s p))
      (termBound K m (Fintype.card ↥S)) := by
  let x := (s p).1
  let q := (s p).2
  let w := extra (2*(j:ℤ)-(2*K+3)+x) (fun i => 2*v i+q i)
  have h1 : dot (allGen S B) (coeff (s p)) = z B (gen S) (s p) := by
    unfold dot
    rw [Fintype.sum_option]
    rfl
  have h2 : dot (allGen S B) w = 2*(j*(B:ℤ)+dot (gen S) v) - (2*K+3)*B +
      z B (gen S) (s p) := by
    rw [dot,Fintype.sum_option]
    simp only [w,allGen,extra,z,dot,mul_add,sum_add_distrib,x,q]
    simp_rw [show ∀ i : ↥S, gen S i * (2*v i) = 2*(gen S i*v i) from fun i => by ring]
    rw [← mul_sum]
    ring
  obtain ⟨hx,hx',hq⟩ := digits hs p
  have hu : 8*(K:ℤ)+4+3*m ≤ digitBound K m := by
    unfold digitBound; push_cast; nlinarith
  have hc : error (coeff (s p)) (digitBound K m) := by
    rintro (_|i)
    · change |(s p).1| ≤ _
      rw [abs_le]; omega
    · exact (hq i).trans (by omega)
  have hw : error w (digitBound K m) := by
    rintro (_|i)
    · change |2*(j:ℤ)-(2*K+3)+(s p).1| ≤ _
      rw [abs_le]; omega
    · change |2*v i+(s p).2 i| ≤ _
      have h3 := abs_le.mp (hv i)
      have h4 := abs_le.mp (hq i)
      rw [abs_le]; omega
  have h3 := Fits.quad S B α Δ hc hw
  rw [h1,h2] at h3
  unfold termBound
  convert h3 using 1
  unfold project Stage.digit
  ring

theorem propagate (hj : j ≤ K) (hm : R ≤ m)
    (hh : Fits S (h-j*(B:ℤ)) R)
    {s : StringAt ↥S K} (hs : s ∈ strings ↥S K m) (α Δ : ℕ) :
    Fits (advance S B α Δ)
      (α*h + Δ*proj K m B h (gen S) s - j*((α*B:ℕ):ℤ))
      (nextRadius K m (Fintype.card ↥S) R) := by
  have hl := hh.lift B α Δ
  obtain ⟨v,hv,he⟩ := hh
  have hh : h = j*(B:ℤ)+dot (gen S) v := by linarith
  have hf : Fits (advance S B α Δ) (Δ*proj K m B h (gen S) s)
      (places K * (Q K m ^ places K * termBound K m (Fintype.card ↥S))) := by
    rw [proj_eq,mul_sum]
    have hterm (p : Place K) : Fits (advance S B α Δ)
        (Δ*((Q K m:ℤ)^pos p * project K B h (gen S) (s p)))
        (Q K m ^ places K * termBound K m (Fintype.card ↥S)) := by
      have hq : 1 ≤ (Q K m:ℤ) := (Q_lb K m).1.le
      have hp : pos p < places K := by
        rw [← count_places]; exact (Fintype.equivFin _ p).isLt
      have hpow : |(Q K m:ℤ)^pos p| ≤ ((Q K m ^ places K:ℕ):ℤ) := by
        rw [abs_of_nonneg (pow_nonneg (zero_le_one.trans hq) _),Nat.cast_pow]
        exact pow_le_pow_right₀ hq hp.le
      rw [mul_left_comm,hh]
      exact (one_term hj hm hv hs p B α Δ).scale hpow
    simpa only [count_places] using Fits.sum hterm
  have hout := hl.add hf
  rw [Nat.cast_mul,show (α:ℤ)*h+Δ*proj K m B h (gen S) s-j*(α*B) =
      (α:ℤ)*(h-j*B)+Δ*proj K m B h (gen S) s by ring]
  exact hout
end
end E257.Box

/- ShiftStage257 -/
namespace E257.Box
open Finset
open scoped Classical
noncomputable section
variable {S : Finset ℕ} {K H j m B R α Δ s Λ k A : ℕ} {h : ℕ → ℤ}

structure Ready (S : Finset ℕ) (K B R : ℕ) (h : ℕ → ℤ) : Prop where
  affine : ∀ j : ℕ, h j = (2-(j:ℤ))*h 1 + (j-1:ℤ)*h 2
  early : ∀ j : ℕ, 1 ≤ j → j ≤ K → Fits S (h j-j*(B:ℤ)) R

def output (S : Finset ℕ) (K m B α Δ : ℕ) (h : ℤ) (w : StringAt ↥S K) :=
  (α:ℤ)*h + Δ*proj K m B h (gen S) w

theorem start_ready (K R : ℕ) : Ready ∅ K 1 R (fun j => (j:ℤ)) := by
  constructor
  · intro j; push_cast; ring
  · intro j _ _
    refine ⟨fun _ => 0,fun i => by simp,by simp [dot]⟩

theorem Ready.next (h0 : Ready S K B R h) (hm : R ≤ m) (α Δ : ℕ)
    {w : StringAt ↥S K} (hw : w ∈ strings ↥S K m) :
    Ready (advance S B α Δ) K (α*B) (nextRadius K m (Fintype.card ↥S) R)
      (fun j => output S K m B α Δ (h j) w) := by
  constructor
  · intro j
    unfold output proj
    rw [h0.affine j]
    ring
  · intro j hj hj'
    exact propagate hj' hm (h0.early j hj hj') hw α Δ

theorem Ready.through (h0 : Ready S K B R h) (hk : 2 ≤ K) (hj : 1 ≤ j) (hj' : j ≤ H) :
    Fits S (h j-j*(B:ℤ)) (3*H*R) := by
  obtain ⟨v,hv,he⟩ := h0.early 1 (by decide) (by omega)
  obtain ⟨u,hu,hf⟩ := h0.early 2 (by decide) hk
  refine ⟨fun i => (2-(j:ℤ))*v i+(j-1:ℤ)*u i,fun i => ?_,?_⟩
  · push_cast
    exact SmallRadix.radius_transfer _ _ _ _ _ (by omega) (by omega) (hv i) (hu i)
  · have h1 : dot (gen S) (fun i => (2-(j:ℤ))*v i+(j-1:ℤ)*u i) =
        (2-(j:ℤ))*dot (gen S) v + (j-1:ℤ)*dot (gen S) u := by
      unfold dot
      rw [mul_sum,mul_sum,← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [h1,← he,← hf,h0.affine j]
    push_cast
    ring

structure Room (S : Finset ℕ) (K H m R Λ : ℕ) : Prop where
  width : 4*(Fintype.card ↥S+1)*R ≤ m
  gap : Gap ↥S K m Λ
  space : 8*Fintype.card ↥S*(3*(H:ℤ)*R) ≤ Λ

theorem Ready.close (h0 : Ready S K B R h) (hk : 2 ≤ K)
    (hb : Basis (gen S) B Λ) (hr : Room S K H m R Λ) (hj : 1 ≤ j) (hj' : j ≤ H) :
    8*|h j-j*(B:ℤ)| ≤ B := by
  obtain ⟨v,hv,hv'⟩ := h0.through hk hj hj'
  have hΛ : (0:ℤ) < Λ := lt_of_le_of_lt (by positivity) hr.gap.1
  rw [hv']
  exact hb.tiny hΛ _ hv (by push_cast; exact hr.space)

theorem Ready.early_card (h0 : Ready S K B R h) (hr : Room S K H m R Λ)
    (hj : 1 ≤ j) (hj' : j ≤ K) (α Δ : ℕ) :
    (K+1)^8 * ((strings ↥S K m).image (output S K m B α Δ (h j))).card ≤
      (strings ↥S K m).card := by
  obtain ⟨v,hv,he⟩ := h0.early j hj hj'
  exact early_bound (gen S) v hv hr.width hj hj' (by linarith : h j = j*(B:ℤ)+dot (gen S) v) α Δ

theorem Ready.separate (h0 : Ready S K B R h) (hk : 2 ≤ K)
    (hf : Frame s Λ k A B S) (hks : k ≤ s)
    (hr : Room S K H m R Λ) (hj : K+1 ≤ j) (hj' : j ≤ H) (α : ℕ) (hd : 0 < Δ) :
    Set.InjOn (output S K m B α Δ (h j)) (strings ↥S K m) :=
  retained_output (by omega) hj (hf.basis hks) hr.gap
    (h0.close hk (hf.basis hks) hr (by omega) hj') α (by exact_mod_cast hd.ne')
end
end E257.Box

/- PowerBound257 -/
namespace E257.Box
open Finset
open scoped Classical
noncomputable section

def Short (A n : ℕ) (x : ℤ) := |x| ≤ (A:ℤ)^n
variable {A n m : ℕ} {x y : ℤ}

theorem Short.of_le (h : |x| ≤ (A:ℤ)) : Short A 1 x := by
  simpa [Short] using h

theorem Short.nat (h : n ≤ A) : Short A 1 n := by
  simp [Short,h]

theorem Short.mono (h : Short A n x) (ha : 1 ≤ A) (hn : n ≤ m) : Short A m x :=
  le_trans h (pow_le_pow_right₀ (by exact_mod_cast ha) hn)

theorem Short.mul (hx : Short A n x) (hy : Short A m y) : Short A (n+m) (x*y) := by
  unfold Short
  rw [abs_mul,pow_add]
  exact mul_le_mul hx hy (abs_nonneg _) (by positivity)

theorem Short.add (hx : Short A n x) (hy : Short A n y) (ha : 2 ≤ A) :
    Short A (n+1) (x+y) := by
  have ha' : (2:ℤ) ≤ A := by exact_mod_cast ha
  unfold Short
  rw [pow_succ]
  exact (abs_add_le _ _).trans ((add_le_add hx hy).trans
    (by linarith [mul_le_mul_of_nonneg_left ha' (by positivity : 0 ≤ (A:ℤ)^n)]))

theorem Short.sub (hx : Short A n x) (hy : Short A n y) (ha : 2 ≤ A) :
    Short A (n+1) (x-y) := by
  rw [sub_eq_add_neg]
  exact hx.add (by simpa [Short] using hy) ha

theorem Short.diff (hx : Short A n x) (hy : Short A n y) (ha : 2 ≤ A) :
    (x-y).natAbs ≤ A^(n+1) := by
  have hh : |x-y| ≤ (A:ℤ)^(n+1) := hx.sub hy ha
  rw [← Int.natCast_natAbs] at hh
  exact_mod_cast hh

theorem Short.abs (hx : Short A n x) : x.natAbs ≤ A^n := by
  unfold Short at hx
  rw [← Int.natCast_natAbs] at hx
  exact_mod_cast hx

theorem Short.sum {ι : Type*} [Fintype ι] (hc : Fintype.card ι ≤ A)
    {f : ι → ℤ} (hf : ∀ i, Short A n (f i)) : Short A (n+1) (∑ i, f i) := by
  unfold Short
  have h := sum_le_card_nsmul univ (fun i => |f i|) ((A:ℤ)^n) (fun i _ => hf i)
  rw [card_univ,nsmul_eq_mul] at h
  rw [pow_succ']
  exact (abs_sum_le_sum_abs _ _).trans (h.trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)))

variable {S : Finset ℕ} {K H B R Λ j k s : ℕ} {w : StringAt ↥S K} {h : ℕ → ℤ}

structure Sized (S : Finset ℕ) (K H m R A B Λ : ℕ) : Prop where
  basis : Basis (gen S) B Λ
  room : Room S K H m R Λ
  large : 8*(K+H+1) ≤ A
  coeff : Λ ≤ A
  place : places K ≤ A
  top : B ≤ A

theorem Sized.large2 (u : Sized S K H m R A B Λ) : 2 ≤ A := by
  have := u.large; omega

theorem Sized.eq_pow (u : Sized S K H m R A B Λ) (p : Place K) :
    Short A 1 ((Q K m:ℤ)^pos p) := by
  have hq := (Q_lb K m).1.le
  have hp : pos p < places K := by
    rw [← count_places]; exact (Fintype.equivFin _ p).isLt
  have hh : (Q K m:ℤ)^places K ≤ Λ := by
    refine le_trans (le_mul_of_one_le_left (by positivity)
      (show (1:ℤ) ≤ Fintype.card ↥S + (1:ℤ) by omega)) u.room.gap.1.le
  apply Short.of_le
  rw [abs_of_nonneg (pow_nonneg (zero_le_one.trans hq) _)]
  exact (pow_le_pow_right₀ hq hp.le).trans (hh.trans (by exact_mod_cast u.coeff))

theorem Sized.shift (u : Sized S K H m R A B Λ) (hk : 2 ≤ K)
    (hr : Ready S K B R h) (hj : 1 ≤ j) (hj' : j ≤ H) : Short A 3 (h j) := by
  have h1 : Short A 1 (h j-j*(B:ℤ)) := by
    have hh := hr.close hk u.basis u.room hj hj'
    apply Short.of_le
    have := u.top
    omega
  have h2 : Short A 1 j := Short.nat (by have := u.large; omega)
  simpa only [sub_add_cancel] using (h1.mono (by have := u.large; omega) (by decide : 1 ≤ 2)).add
    (h2.mul (Short.nat u.top)) u.large2

theorem Sized.z_bounds (u : Sized S K H m R A B Λ) (hw : w ∈ strings ↥S K m)
    (p : Place K) : 0 < z B (gen S) (w p) ∧ Short A 3 (z B (gen S) (w p)) := by
  obtain ⟨hx,hx',hv⟩ := digits hw p
  have hl : (0:ℤ) < Λ := lt_of_le_of_lt (by positivity) u.room.gap.1
  have ht := u.basis.tiny hl _ hv u.room.gap.2
  have h1 := u.basis.high
  have h2 : Short A 1 (dot (gen S) (w p).2) :=
    Short.of_le (by have := u.top; omega)
  have h3 : Short A 1 (w p).1 := Short.of_le (by
    have := u.large; rw [abs_of_pos (by omega)]; omega)
  unfold z
  constructor
  · have h4 := (abs_le.mp (le_refl |dot (gen S) (w p).2|)).1
    linarith [mul_le_mul_of_nonneg_left hx h1.le]
  · exact ((Short.nat u.top).mul h3).add
      (h2.mono (by have := u.large; omega) (by decide)) u.large2
end
end E257.Box

/- UV257 -/
namespace E257.Box
open Finset
open scoped Classical
noncomputable section
variable {S : Finset ℕ} {K H m B R Λ j A : ℕ} {w : StringAt ↥S K} {h : ℕ → ℤ}

theorem Sized.U_bound (u : Sized S K H m R A B Λ) (hw : w ∈ strings ↥S K m) :
    0 ≤ U K m B (gen S) w ∧ Short A 6 (U K m B (gen S) w) := by
  unfold U
  constructor
  · exact mul_nonneg (by decide) (sum_nonneg fun p _ =>
      mul_nonneg (by positivity) (u.z_bounds hw p).1.le)
  · have h2 : Short A 1 2 := Short.of_le (by norm_num; have := u.large; omega)
    have hc : Fintype.card (Place K) ≤ A := by rw [count_places]; exact u.place
    exact h2.mul (Short.sum hc fun p => (u.eq_pow p).mul (u.z_bounds hw p).2)

theorem Sized.V_bound (u : Sized S K H m R A B Λ) (hw : w ∈ strings ↥S K m) :
    Short A 9 (V K m B (gen S) w) := by
  have h2 : Short A 1 (2*(K:ℤ)+3) :=
    Short.of_le (by rw [abs_of_nonneg (by positivity)]; have := u.large; omega)
  have hc : Fintype.card (Place K) ≤ A := by rw [count_places]; exact u.place
  apply Short.sum (n:=8) hc
  intro p
  have hz := (u.z_bounds hw p).2
  have h1 := ((h2.mul (Short.nat u.top)).mul hz).mono
    (by have := u.large; omega) (by decide : 1+1+3 ≤ 6)
  have h3 := hz.mul hz
  rw [← sq] at h3
  exact (u.eq_pow p).mul (h1.sub h3 u.large2)

theorem Sized.proj_bound (u : Sized S K H m R A B Λ) (hw : w ∈ strings ↥S K m)
    (hk : 2 ≤ K) (hr : Ready S K B R h) (hj : 1 ≤ j) (hj' : j ≤ H) :
    Short A 10 (proj K m B (h j) (gen S) w) :=
  ((u.shift hk hr hj hj').mul (u.U_bound hw).2).sub (u.V_bound hw) u.large2

theorem Sized.no_cross (u : Sized S K H m R A B Λ) (hk : 2 ≤ K)
    {w' : StringAt ↥S K} (hw : w ∈ strings ↥S K m) (hw' : w' ∈ strings ↥S K m)
    {h' : ℕ → ℤ} (hr : Ready S K B R h) (hr' : Ready S K B R h')
    (hj : 1 ≤ j) (hj' : j ≤ H) {j' : ℕ} (hj1 : 1 ≤ j') (hj2 : j' ≤ H)
    {α Δ : ℕ} (hα : Δ*A^11 < α)
    (he : output S K m B α Δ (h j) w = output S K m B α Δ (h' j') w') :
    h j = h' j' := by
  have h1 := (u.proj_bound hw' hk hr' hj1 hj2).sub (u.proj_bound hw hk hr hj hj') u.large2
  unfold Short at h1
  have he' : (α:ℤ)*(h j-h' j') = Δ*(proj K m B (h' j') (gen S) w' -
      proj K m B (h j) (gen S) w) := by unfold output at he; linarith
  have hh := congrArg abs he'
  rw [abs_mul,abs_mul,abs_of_nonneg (Int.natCast_nonneg _),
    abs_of_nonneg (Int.natCast_nonneg _)] at hh
  by_contra hn
  have h2 := le_mul_of_one_le_right (Int.natCast_nonneg α) (Int.one_le_abs (sub_ne_zero.mpr hn))
  rw [hh] at h2
  have h3 := h2.trans (mul_le_mul_of_nonneg_left h1 (Int.natCast_nonneg Δ))
  exact hα.not_ge (by exact_mod_cast h3)
end
end E257.Box

/- LabelSieve257 -/
namespace E257.CRT
open Finset Real
open scoped Classical
noncomputable section

variable {ι : Type*} [Fintype ι] {Δ P N A C : ℕ}

def label (Δ C : ℕ) (u : ℤ) := 1+Δ*(C+u.toNat)
def cutoff (P N : ℕ) := exp (log P/(200000*N))

theorem label_cop (Δ C : ℕ) (u : ℤ) : Nat.Coprime (label Δ C u) Δ := by
  rw [label,mul_comm Δ,Nat.coprime_add_mul_right_left]
  exact Nat.coprime_one_left _

theorem label_int (Δ C : ℕ) {u : ℤ} (hu : 0 ≤ u) :
    (label Δ C u:ℤ) = 1+(Δ:ℤ)*(C+u) := by simp [label,Int.toNat_of_nonneg hu]

theorem choose_offset (u : ι → ℤ) (hn : 0 < Fintype.card ι) (hΔ : 0 < Δ)
    (ht : 1 < log P) (hr : Sieve.Room (log P) (Fintype.card ι) (Sieve.depth (log P)))
    (hs : ∀ p : ℕ, p.Prime → p ≤ 2*Fintype.card ι → p ∣ Δ) :
    ∃ C ∈ Ico P (2*P), ∀ i, Sieve.rough (cutoff P (Fintype.card ι)) (label Δ C (u i)) := by
  let e := Fintype.equivFin ι
  let a := fun i => label Δ P (u (e.symm i))
  have hp : 0 < P := Nat.pos_of_ne_zero (by intro he; norm_num [he] at ht)
  have hlen : exp (98*log P/100) ≤ P := by
    have h1 : exp (98*log P/100) ≤ exp (log P) := exp_le_exp.mpr (by linarith)
    rwa [exp_log (by positivity)] at h1
  obtain ⟨x,hx,h⟩ := Sieve.rough_labels ht hn hΔ hr hlen hs a (fun _ => label_cop _ _ _)
  refine ⟨P+x,mem_Ico.mpr ⟨by omega,by omega⟩,?_⟩
  intro i p hpr hd
  apply h (e i) p hpr
  rw [show a (e i)+Δ*x = label Δ (P+x) (u i) by simp only [a,e.symm_apply_apply,label]; ring]
  exact hd

theorem label_omega {d : ℕ} (hn : 0 < N) (ht : 1 < log P)
    (hp : 0 < d) (hd : d ≤ P^2) (hr : Sieve.rough (cutoff P N) d) :
    d.primeFactorsList.length ≤ 400000*N := by
  have h1 := Sieve.rough_length hp.ne' hr
  have h2 := log_le_log (by positivity : (0:ℝ) < d) (show (d:ℝ) ≤ P^2 by exact_mod_cast hd)
  rw [log_pow] at h2
  have h3 := h1.trans h2
  rw [← mul_div_assoc,div_le_iff₀ (by positivity)] at h3
  have h4 : (d.primeFactorsList.length:ℝ) ≤ 400000*N := by
    apply le_of_mul_le_mul_right _ (show 0 < log P by linarith)
    push_cast at h3
    linarith
  exact_mod_cast h4

structure Bank (u : ι → ℤ) (Δ P C A : ℕ) : Prop where
  range : C ∈ Ico P (2*P)
  nonneg : ∀ i, 0 ≤ u i
  coprime : ∀ i j, i ≠ j → Nat.Coprime (label Δ C (u i)) (label Δ C (u j))
  lower : ∀ i, 1 < label Δ C (u i)
  upper : ∀ i, label Δ C (u i) ≤ P^2
  primes : ∀ i, Stage.Rough (A^11) (label Δ C (u i))
  length : ∀ i, (label Δ C (u i)).primeFactorsList.length ≤ 400000*Fintype.card ι

theorem bank_exists (u : ι → ℤ) (hn : 0 < Fintype.card ι) (hΔ : 0 < Δ) (hA : 2 ≤ A)
    (hΔ' : 4*Δ ≤ P) (hc : (A:ℝ)^11 ≤ cutoff P (Fintype.card ι))
    (ha : A^11 ≤ P) (ht : 1 < log P)
    (hr : Sieve.Room (log P) (Fintype.card ι) (Sieve.depth (log P)))
    (hs : ∀ p : ℕ, p.Prime → p ≤ 2*Fintype.card ι → p ∣ Δ)
    (hu : ∀ i, 0 ≤ u i ∧ (u i).natAbs ≤ A^6) (hi : Function.Injective u) :
    ∃ C, Bank u Δ P C A := by
  obtain ⟨C,hC,hrough⟩ := choose_offset u hn hΔ ht hr hs
  obtain ⟨hlo,hup⟩ := mem_Ico.mp hC
  have hp : 0 < P := by omega
  have primes (i) : Stage.Rough (A^11) (label Δ C (u i)) := by
    intro p hpr hd
    exact_mod_cast hc.trans_lt (hrough i p hpr hd)
  have lower (i) : 1 < label Δ C (u i) :=
    Nat.lt_add_of_pos_right (Nat.mul_pos hΔ (Nat.add_pos_left (hp.trans_le hlo) _))
  have upper (i) : label Δ C (u i) ≤ P^2 := by
    have h1 : (u i).toNat ≤ P := (show (u i).toNat ≤ (u i).natAbs by omega).trans
      ((hu i).2.trans ((Nat.pow_le_pow_right (by omega : 0 < A) (by decide : 6 ≤ 11)).trans ha))
    unfold label
    have h2 := Nat.mul_le_mul hΔ' (show C+(u i).toNat ≤ 3*P by omega)
    nlinarith
  refine ⟨C,hC,fun i => (hu i).1,?_,lower,upper,primes,
    fun i => label_omega hn ht (Nat.zero_lt_of_lt (lower i)) (upper i) (hrough i)⟩
  intro i j hij
  have hne : u j-u i ≠ 0 := sub_ne_zero.mpr (hi.ne hij.symm)
  have hsize : (u j-u i).natAbs ≤ A^11 := by
    refine (Int.natAbs_sub_le _ _).trans ?_
    have h2 := Nat.pow_le_pow_right (by omega : 0 < A) (by decide : 7 ≤ 11)
    refine le_trans ?_ h2
    rw [pow_succ]
    nlinarith [(hu i).2,(hu j).2,Nat.mul_le_mul_left (A^6) hA]
  apply Stage.disjoint_labels (primes i) (label_cop _ _ _) hne hsize
  rw [label_int _ _ (hu i).1,label_int _ _ (hu j).1]
  ring
end
end E257.CRT

/- StageScale257 -/
namespace E257.Box
open Real Finset
open scoped Classical
noncomputable section
variable {A s n Δ C : ℕ}

def charge (s n : ℕ) := 100000000*n*2^(s+1)
def heightAt (A s n : ℕ) := A^charge s n
def enlarge (A s n : ℕ) := (heightAt A s n)^(20*(n+1))

theorem charge_le (hn : 0 < n) (s : ℕ) :
    11 ≤ charge s n ∧ 2^(s+1)+1 ≤ charge s n ∧ 2200000*n ≤ charge s n := by
  unfold charge
  have h : 1 ≤ (2:ℕ)^(s+1) := Nat.one_le_pow _ _ (by decide)
  have h1 := Nat.mul_le_mul_left (100000000*n) h
  have h2 := Nat.mul_le_mul_right (2^(s+1)) (Nat.mul_le_mul_left 100000000 hn)
  omega

theorem height_lb (hA : 2 ≤ A) (hn : 0 < n) (s : ℕ) :
    A^11 ≤ heightAt A s n ∧ 4*A ≤ heightAt A s n := by
  have h1 : A^11 ≤ heightAt A s n :=
    Nat.pow_le_pow_right (by omega) (charge_le hn s).1
  refine ⟨h1,le_trans ?_ h1⟩
  have h2 : 4 ≤ A^2 := by nlinarith
  exact (Nat.mul_le_mul_right A h2).trans (Nat.pow_le_pow_right (by omega)
    (show 2+1 ≤ 11 by decide))

theorem cutoff_lb (hA : 2 ≤ A) (hn : 0 < n) (s : ℕ) :
    (A:ℝ)^11 ≤ CRT.cutoff (heightAt A s n) n := by
  have ha : 1 ≤ (A:ℝ) := by exact_mod_cast (show 1 ≤ A by omega)
  have ha' : (0:ℝ) < A := by linarith
  rw [CRT.cutoff,← log_le_iff_le_exp (by positivity),log_pow,heightAt,Nat.cast_pow,log_pow,
    le_div_iff₀ (by positivity)]
  have h1 : (2200000:ℝ)*n ≤ charge s n := by exact_mod_cast (charge_le hn s).2.2
  push_cast
  linarith [mul_le_mul_of_nonneg_right h1 (log_nonneg ha)]

theorem stage_growth (hA : 2 ≤ A) (hn : 0 < n)
    (hd : 1 ≤ Δ) (hd' : Δ ≤ A) (hC : C ∈ Ico (heightAt A s n) (2*heightAt A s n)) :
    let α := 1+Δ*C
    A ≤ enlarge A s n ∧ Δ*A^11 < α ∧
      Δ*(A*A^(2^(s+1))) ≤ α ∧ α*A ≤ enlarge A s n := by
  let P := heightAt A s n
  obtain ⟨hc,hc'⟩ := mem_Ico.mp hC
  obtain ⟨hp,hp'⟩ := height_lb hA hn s
  have ha : A ≤ P := by unfold P; omega
  have hb : 1 ≤ P := by omega
  have h1 : P^4 ≤ enlarge A s n := Nat.pow_le_pow_right hb (show 4 ≤ 20*(n+1) by omega)
  have h2 : A ≤ enlarge A s n :=
    (ha.trans (Nat.le_self_pow (by decide : (4:ℕ) ≠ 0) _)).trans h1
  have h3 : Δ*A^11 < 1+Δ*C := by
    have := Nat.mul_le_mul_left Δ (hp.trans hc)
    omega
  have h4 := SmallRadix.offset_gap (D:=Δ) le_rfl (show 1 ≤ A by omega)
    (charge_le hn s).2.1 hc
  refine ⟨h2,h3,h4,le_trans ?_ h1⟩
  have h5 : 1+Δ*C ≤ P^2 := by
    have h6 : 4*Δ ≤ P := (Nat.mul_le_mul_left _ hd').trans hp'
    have h7 := Nat.mul_le_mul h6 hc'.le
    change 4*Δ*C ≤ P*(2*P) at h7
    nlinarith [show 2 ≤ P by omega]
  have h8 : A ≤ P^2 := ha.trans (Nat.le_self_pow (by decide) _)
  rw [show (4:ℕ) = 2+2 from rfl,pow_add]
  exact Nat.mul_le_mul h5 h8

theorem enlarge_modulus {ι : Type*} [Fintype ι] (hA : 2 ≤ A)
    (hn : 0 < Fintype.card ι) (hd : Δ ≤ A)
    {u : ι → ℤ} (bank : CRT.Bank u Δ (heightAt A s (Fintype.card ι)) C A) :
    Δ * ∏ i, CRT.label Δ C (u i)^2 ≤ enlarge A s (Fintype.card ι) := by
  let P := heightAt A s (Fintype.card ι)
  have h1 : A ≤ P := le_trans (by omega : A ≤ 4*A) (height_lb hA hn s).2
  calc
    _ ≤ P * ∏ _i : ι, (P^2)^2 := Nat.mul_le_mul (hd.trans h1)
      (Finset.prod_le_prod fun i _ => Nat.pow_le_pow_left (bank.upper i) 2)
    _ = P^(4*Fintype.card ι+1) := by
      rw [prod_const,card_univ,← pow_mul,← pow_mul,pow_succ']
      rw [← mul_assoc]; rfl
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (show 4*Fintype.card ι+1 ≤ 20*(Fintype.card ι+1) by omega)
end
end E257.Box

/- ChooseStage257 -/
namespace E257.Box
open Real Finset
open scoped Classical
noncomputable section
variable {S : Finset ℕ} {K H m B R Λ j k A s Δ C : ℕ}

abbrev Pick (S : Finset ℕ) (K m : ℕ) := ↥(strings ↥S K m)
def number (S : Finset ℕ) (K m : ℕ) := Fintype.card (Pick S K m)
def U' (B : ℕ) (w : Pick S K m) := U K m B (gen S) w.val
def V' (B : ℕ) (w : Pick S K m) := V K m B (gen S) w.val
def slope (B Δ C : ℕ) (w : Pick S K m) := CRT.label Δ C (U' B w)
def shift (B Δ C : ℕ) (w : Pick S K m) (x : ℤ) :=
  (slope B Δ C w:ℤ)*x - Δ*V' B w
def modulus (S : Finset ℕ) (K m B Δ C : ℕ) :=
  Δ * ∏ w : Pick S K m, slope B Δ C w ^ 2
def offset (Δ C : ℕ) := 1+Δ*C

theorem number_pos (S : Finset ℕ) (K m : ℕ) : 0 < number S K m := by
  rw [number,Fintype.card_coe]
  exact lt_of_lt_of_le (by positivity) (strings_count _ _ _).1

theorem shift_eq (h : Sized S K H m R A B Λ) (w : Pick S K m)
    (Δ C : ℕ) (x : ℤ) :
    shift B Δ C w x = output S K m B (offset Δ C) Δ x w.val := by
  rw [shift,slope,U',CRT.label_int _ _ (h.U_bound w.property).1]
  unfold V' output offset proj
  push_cast
  ring

structure Selected (S : Finset ℕ) (K H m R A B Λ s k Δ C : ℕ) : Prop where
  frame : Frame s Λ k A B S
  sized : Sized S K H m R A B Λ
  index : k < s
  Kmin : 2 ≤ K
  pos : 1 ≤ Δ
  old : Δ ≤ A
  bank : CRT.Bank (fun w : Pick S K m => U' B w) Δ (heightAt A s (number S K m)) C A

theorem choose_stage (h : Sized S K H m R A B Λ) (f : Frame s Λ k A B S)
    (hk : k < s) (hK : 2 ≤ K) (hd : 1 ≤ Δ) (hd' : Δ ≤ A)
    (ht : 1 < log (heightAt A s (number S K m)))
    (hr : Sieve.Room (log (heightAt A s (number S K m))) (number S K m)
      (Sieve.depth (log (heightAt A s (number S K m)))))
    (hs : ∀ p : ℕ, p.Prime → p ≤ 2*number S K m → p ∣ Δ) :
    ∃ C, Selected S K H m R A B Λ s k Δ C := by
  have hn := number_pos S K m
  obtain ⟨ha,hb⟩ := height_lb h.large2 hn s
  have hu (w : Pick S K m) := h.U_bound w.property
  have hi : Function.Injective (fun w : Pick S K m => U' B w) := by
    intro i j hij
    exact Subtype.ext (distinct_U h.basis h.room.gap i.property j.property hij)
  obtain ⟨C,hc⟩ := CRT.bank_exists _ hn hd h.large2 ((Nat.mul_le_mul_left _ hd').trans hb)
    (cutoff_lb h.large2 hn s) ha ht hr hs (fun w => ⟨(hu w).1,(hu w).2.abs⟩) hi
  exact ⟨C,f,h,hk,hK,hd,hd',hc⟩

variable (h : Selected S K H m R A B Λ s k Δ C)
include h

theorem Selected.growth :
    let A' := enlarge A s (number S K m)
    A ≤ A' ∧ Δ*A^11 < offset Δ C ∧
      Frame s Λ (k+1) A' (offset Δ C * B) (advance S B (offset Δ C) Δ) ∧
      modulus S K m B Δ C ≤ A' := by
  have hn := number_pos S K m
  obtain ⟨ha,hα,ht,hb⟩ := stage_growth h.sized.large2 hn h.pos h.old h.bank.range
  have h1 := (Nat.mul_le_mul_left Δ (Nat.mul_le_mul_right (A^(2^(s+1)))
    h.sized.coeff)).trans ht
  exact ⟨ha,hα,h.frame.next ha h.pos (h.old.trans ha) h1
    ((Nat.mul_le_mul_left _ h.sized.top).trans hb),enlarge_modulus h.sized.large2 hn h.old h.bank⟩

theorem Selected.next {f : ℕ → ℤ} (hr : Ready S K B R f) (w : Pick S K m) :
    Ready (advance S B (offset Δ C) Δ) K (offset Δ C*B)
      (nextRadius K m (Fintype.card ↥S) R) (fun j => shift B Δ C w (f j)) := by
  simp_rw [shift_eq h.sized]
  exact hr.next (by nlinarith [h.sized.room.width]) _ _ w.property

theorem Selected.early {f : ℕ → ℤ} (hr : Ready S K B R f)
    (hj : 1 ≤ j) (hj' : j ≤ K) :
    (K+1)^8 * (univ.image (fun w : Pick S K m => shift B Δ C w (f j))).card ≤ number S K m := by
  have hsub : (univ.image (fun w : Pick S K m => shift B Δ C w (f j))) ⊆
      (strings ↥S K m).image (output S K m B (offset Δ C) Δ (f j)) := by
    apply image_subset_iff.mpr
    exact fun w _ => mem_image.mpr ⟨w.val,w.property,(shift_eq h.sized w _ _ _).symm⟩
  rw [number,Fintype.card_coe]
  exact (Nat.mul_le_mul_left _ (card_le_card hsub)).trans
    (hr.early_card h.sized.room hj hj' _ _)

theorem Selected.distinct {f f' : ℕ → ℤ} (hr : Ready S K B R f) (hr' : Ready S K B R f')
    (hj : K+1 ≤ j) (hj' : j ≤ H) {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ H)
    {w w' : Pick S K m} (he : shift B Δ C w (f j) = shift B Δ C w' (f' i)) :
    f j = f' i ∧ w = w' := by
  rw [shift_eq h.sized,shift_eq h.sized] at he
  have he' := h.sized.no_cross h.Kmin w.property w'.property hr hr' (by omega : 1 ≤ j)
    hj' hi hi' h.growth.2.1 he
  rw [← he'] at he
  exact ⟨he',Subtype.ext (hr.separate h.Kmin h.frame h.index.le h.sized.room hj hj' _
    h.pos w.property w'.property he)⟩
end
end E257.Box

/- Spare257 -/
namespace E257.CRT
open Finset
variable {y W V g h d p D a e k n j : ℕ}

/-- One unused factor of each prime of the modulus. -/
def Spare (W g : ℕ) := ∀ p : ℕ, p.Prime → p ∣ W → g*p ∣ W

theorem Spare.coprime (hs : Spare W (Nat.gcd y W)) (hw : 0 < W) :
    Nat.Coprime (y / Nat.gcd y W) W := by
  apply Nat.coprime_of_dvd
  intro p hp hd hW
  have h := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right y hw)
  exact hp.coprime_iff_not_dvd.mp (h.of_dvd_left hd)
    (Nat.dvd_div_of_mul_dvd (hs p hp hW))

theorem Spare.mul (ha : Spare W g) (hb : Spare V h) (hg : g ∣ W) (hh : h ∣ V) :
    Spare (W*V) (g*h) := by
  intro p hp hd
  rcases hp.dvd_mul.mp hd with h1|h2
  · rw [mul_right_comm]; exact Nat.mul_dvd_mul (ha p hp h1) hh
  · rw [mul_assoc]; exact Nat.mul_dvd_mul hg (hb p hp h2)

theorem Spare.square (d : ℕ) : Spare (d^2) d := by
  intro p hp hd
  rw [sq]
  exact Nat.mul_dvd_mul_left _ (hp.dvd_of_dvd_pow hd)

theorem Spare.one (W : ℕ) : Spare W 1 := by
  intro p _ hd; simpa using hd

theorem Spare.power (hg : g ∣ W^D) (h : g < 2^D) (hw : 0 < W) :
    Spare (W^D) g := by
  intro p hp hd
  apply (Nat.dvd_div_iff_mul_dvd hg).mp
  by_contra hno
  have hc := (hp.coprime_iff_not_dvd.mpr hno).pow_left D
  have hpw : p^D ∣ g * (W^D / g) := by
    rw [Nat.mul_div_cancel' hg]
    exact pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hd) D
  have hle := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hg (pow_pos hw D))
    (hc.dvd_of_dvd_mul_right hpw)
  exact h.not_ge ((Nat.pow_le_pow_left hp.two_le D).trans hle)

theorem offset (hw : 0 < W) (a k : ℕ) : ∃ n, n+k ≡ a [MOD W] := by
  refine ⟨a+(W-1)*k,?_⟩
  rw [add_assoc,← Nat.succ_mul, show (W-1).succ = W by omega]
  exact (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right W k)).add_left a |>.trans (by rw [add_zero])

theorem solve (hw : 0 < W) (he : Nat.Coprime W e) (a k : ℕ) :
    ∃ n, e*(n+k) ≡ a [MOD W] := by
  obtain ⟨x,hx,he'⟩ := Nat.chineseRemainder he a 0
  obtain ⟨d,rfl⟩ := Nat.modEq_zero_iff_dvd.mp he'
  obtain ⟨n,hn⟩ := offset hw d k
  exact ⟨n,(hn.mul_left _).trans hx⟩

theorem gcd_control (ha : 0 < a) (he : a < e) (h : e*(n+k) ≡ a [MOD W]) (j : ℕ) :
    Nat.gcd (n+j) W ≤ a + e*(k+j) := by
  let g := Nat.gcd (n+j) W
  have h1 : e*(n+k) ≡ a [MOD g] := h.of_dvd (Nat.gcd_dvd_right _ _)
  have h2 : e*(n+j) ≡ 0 [MOD g] :=
    Nat.modEq_zero_iff_dvd.mpr ((Nat.gcd_dvd_left _ _).trans (dvd_mul_left _ _))
  have h3 : e*k ≡ a+e*j [MOD g] := by
    have h4 := (h2.add_right (e*k)).symm.trans (show e*(n+j)+e*k ≡ a+e*j [MOD g] by
      rw [show e*(n+j)+e*k = e*(n+k)+e*j by ring]
      exact h1.add_right _)
    rwa [zero_add] at h4
  have hne : a+e*j ≠ e*k := by
    intro heq
    have hd : e ∣ a + e*j := heq.symm ▸ dvd_mul_right _ _
    exact he.not_ge (Nat.le_of_dvd ha ((Nat.dvd_add_left (dvd_mul_right _ _)).mp hd))
  have hd := Int.natAbs_dvd_natAbs.mpr (Nat.modEq_iff_dvd.mp h3)
  have hp : 0 < ((↑(a+e*j):ℤ)-↑(e*k)).natAbs := by omega
  have hle : g ≤ ((↑(a+e*j):ℤ)-↑(e*k)).natAbs := Nat.le_of_dvd hp hd
  change g ≤ _
  rw [mul_add]
  omega
end E257.CRT

/- CRTClass257 -/
namespace E257.CRT
open Finset
open scoped Classical
noncomputable section
variable {ι : Type*} [Fintype ι] {W V n r y : ℕ} {f : ι → ℕ} {x : ℤ}

def At (r W : ℕ) (y : ℕ) (x : ℤ) := (y:ℤ) ≡ r + x [ZMOD (W:ℤ)]

theorem At.of_dvd (h : At r W y x) (hv : V ∣ W) : At r V y x :=
  Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hv) h

theorem At.change {r' : ℕ} {x' : ℤ} (h : At r W y x) (hr : r ≡ r' [MOD W])
    (hx : x ≡ x' [ZMOD (W:ℤ)]) : At r' W y x' :=
  Int.ModEq.trans h ((Int.natCast_modEq_iff.mpr hr).add hx)

theorem At.same {y' : ℕ} (h : At r W y x) (h' : At r W y' x) :
    Nat.gcd y W = Nat.gcd y' W :=
  (Int.natCast_modEq_iff.mp (Int.ModEq.trans h (Int.ModEq.symm h'))).gcd_eq

theorem representative (hw : 0 < W) (x : ℤ) :
    ∃ a : ℕ, (a:ℤ) ≡ x [ZMOD (W:ℤ)] := by
  refine ⟨(x%(W:ℤ)).toNat,?_⟩
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity))]
  exact Int.emod_emod _ _

theorem At.exists (hw : 0 < W) (r : ℕ) (x : ℤ) : ∃ y, At r W y x :=
  representative hw _

theorem two_classes (h : Nat.Coprime W V) (hv : 0 < V) (r : ℕ) (x : ℤ) :
    ∃ a : ℕ, a ≡ r [MOD W] ∧ (a:ℤ) ≡ x [ZMOD (V:ℤ)] := by
  obtain ⟨b,hb⟩ := representative hv x
  obtain ⟨a,ha,ha'⟩ := Nat.chineseRemainder h r b
  exact ⟨a,ha,(Int.natCast_modEq_iff.mpr ha').trans hb⟩

def Pair (f : ι → ℕ) := ∀ i j, i ≠ j → Nat.Coprime (f i) (f j)

theorem many_classes (hp : ∀ i, 0 < f i) (hc : Pair f)
    (hw : ∀ i, Nat.Coprime W (f i)) (r : ℕ) (c : ι → ℤ) :
    ∃ a : ℕ, a ≡ r [MOD W] ∧ ∀ i, (a:ℤ) ≡ c i [ZMOD (f i:ℤ)] := by
  choose b hb using fun i => representative (hp i) (c i)
  obtain ⟨m,hm⟩ := Nat.chineseRemainderOfFinset b f univ (fun i _ => (hp i).ne')
    (fun i _ j _ => hc i j)
  obtain ⟨a,ha,ha'⟩ := Nat.chineseRemainder
    (Nat.Coprime.prod_right (s:=f) (t:=univ) (fun i _ => hw i)) r m
  refine ⟨a,ha,fun i => ?_⟩
  have h1 := (ha'.of_dvd (dvd_prod_of_mem f (mem_univ i))).trans (hm i (mem_univ i))
  exact (Int.natCast_modEq_iff.mpr h1).trans (hb i)

omit [Fintype ι]
theorem Pair.pow (h : Pair f) (n : ℕ) : Pair (fun i => f i^n) :=
  fun i j hij => ((h i j hij).pow_left n).pow_right n

theorem Pair.gcd_prod (h : Pair f) (y : ℕ) (s : Finset ι) :
    Nat.gcd y (∏ i ∈ s, f i) = ∏ i ∈ s, Nat.gcd y (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hc : Nat.Coprime (f i) (∏ j ∈ s, f j) :=
      Nat.Coprime.prod_right fun j hj => h i j (by rintro rfl; contradiction)
    rw [prod_insert hi,prod_insert hi,hc.gcd_mul,ih]

theorem Pair.spare_prod (h : Pair f) (y : ℕ) (s : Finset ι)
    (hs : ∀ i, Spare (f i) (Nat.gcd y (f i))) :
    Spare (∏ i ∈ s, f i) (Nat.gcd y (∏ i ∈ s, f i)) := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty,Nat.gcd_one_right]; exact Spare.one _
  | @insert i s hi ih =>
    have hc : Nat.Coprime (f i) (∏ j ∈ s, f j) :=
      Nat.Coprime.prod_right fun j hj => h i j (by rintro rfl; contradiction)
    rw [prod_insert hi,hc.gcd_mul]
    exact (hs i).mul ih (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)

theorem square_exact {q : ℤ} (he : (y:ℤ) = (n:ℤ)*q) (hc : n.Coprime q.natAbs) :
    Nat.gcd y (n^2) = n := by
  have h : y = n*q.natAbs := by simpa [Int.natAbs_mul] using congrArg Int.natAbs he
  rw [h,sq,Nat.gcd_mul_left,hc.symm.gcd_eq_one,mul_one]

theorem square_absent (hc : n.Coprime y) : Nat.gcd y (n^2) = 1 :=
  (hc.symm.pow_right 2).gcd_eq_one
end
end E257.CRT

/- StageClass257 -/
namespace E257.Box
open Finset CRT
open scoped Classical
noncomputable section
variable {S : Finset ℕ} {K H m B R Λ j k A s Δ C y r r' : ℕ}

def factor (B Δ C : ℕ) (w : Pick S K m) := slope B Δ C w ^ 2
def added (S : Finset ℕ) (K m B Δ C : ℕ) := ∏ w : Pick S K m, factor B Δ C w
def Classes (S : Finset ℕ) (K m B Δ C r r' : ℕ) :=
  r' ≡ r [MOD Δ] ∧ ∀ w : Pick S K m, (r':ℤ) ≡ (Δ:ℤ)*V' B w [ZMOD (factor B Δ C w:ℤ)]

theorem old_cop (S : Finset ℕ) (K m B Δ C : ℕ) : Nat.Coprime Δ (added S K m B Δ C) :=
  Nat.Coprime.prod_right fun _ _ => ((label_cop _ _ _).symm.pow_right 2)

theorem shift_preserves (w : Pick S K m) (B Δ C : ℕ) (x : ℤ) :
    shift B Δ C w x ≡ x [ZMOD (Δ:ℤ)] := by
  rw [Int.modEq_iff_dvd,shift,slope,label]
  push_cast
  exact ⟨V' B w - (C+((U' B w).toNat:ℤ))*x,by ring⟩

theorem Classes.previous (hc : Classes S K m B Δ C r r') {w : Pick S K m} {x : ℤ}
    (hy : At r' (modulus S K m B Δ C) y (shift B Δ C w x)) : At r Δ y x :=
  (hy.of_dvd (dvd_mul_right Δ _)).change hc.1 (shift_preserves _ _ _ _ _)

variable (h : Selected S K H m R A B Λ s k Δ C)
include h

theorem Selected.pair : Pair (@factor S K m B Δ C) :=
  Pair.pow (f:=@slope S K m B Δ C) h.bank.coprime 2

theorem Selected.classes (r : ℕ) : ∃ r', Classes S K m B Δ C r r' :=
  many_classes (f:=@factor S K m B Δ C) (fun i => pow_pos (Nat.zero_lt_of_lt (h.bank.lower i)) 2)
    h.pair (fun _ => ((label_cop _ _ _).symm.pow_right 2)) r (fun w => Δ*V' B w)

theorem Selected.gcd_one_label (hc : Classes S K m B Δ C r r')
    {f : ℕ → ℤ} (hr : Ready S K B R f) (hj : 1 ≤ j) (hj' : j ≤ H)
    {w : Pick S K m} (hy : At r' (modulus S K m B Δ C) y (shift B Δ C w (f j)))
    (v : Pick S K m) :
    let g := Nat.gcd y (factor B Δ C v)
    (g = slope B Δ C v ∧ shift B Δ C w (f j) = shift B Δ C v (f j)) ∨
    (g = 1 ∧ shift B Δ C w (f j) ≠ shift B Δ C v (f j)) := by
  let n : ℤ := y - shift B Δ C w (f j)
  have hd : factor B Δ C v ∣ modulus S K m B Δ C :=
    (dvd_prod_of_mem _ (mem_univ v)).trans (dvd_mul_left _ _)
  have hn : (slope B Δ C v:ℤ)^2 ∣ n - Δ*V' B v := by
    have h1 := hy.of_dvd hd
    unfold At at h1
    have h2 : n ≡ r' [ZMOD (factor B Δ C v:ℤ)] :=
      (h1.sub (Int.ModEq.refl (shift B Δ C w (f j)))).trans (by rw [add_sub_cancel_right])
    have h3 := Int.modEq_iff_dvd.mp ((h2.trans (hc.2 v)).symm)
    simpa only [factor,Nat.cast_pow] using h3
  have hb := h.sized.basis.high
  have h1 := hr.close h.Kmin h.sized.basis h.sized.room hj hj'
  have hnz : f j ≠ 0 := by
    have hh : (B:ℤ) ≤ j*(B:ℤ) := le_mul_of_one_le_left hb.le (by omega)
    have := (abs_le.mp (le_refl |f j-j*(B:ℤ)|)).1
    omega
  have hh := (h.sized.shift h.Kmin hr hj hj').mono
    (by have := h.sized.large2; omega) (by decide : 3 ≤ 11)
  let t := proj K m B (f j) (gen S) w.val - proj K m B (f j) (gen S) v.val
  have hsub : t.natAbs ≤ A^11 :=
    (h.sized.proj_bound w.property h.Kmin hr hj hj').diff
      (h.sized.proj_bound v.property h.Kmin hr hj hj') h.sized.large2
  have he : shift B Δ C w (f j) - shift B Δ C v (f j) = Δ*t := by
    rw [shift_eq h.sized,shift_eq h.sized]; unfold output t; ring
  have he' : (y:ℤ) = n + ((slope B Δ C v:ℤ)*f j - Δ*V' B v) + Δ*t := by
    change (y:ℤ) = n + shift B Δ C v (f j) + Δ*t
    unfold n; linarith
  rcases Stage.competitor (d:=slope B Δ C v) (Δ:=Δ) (h.bank.primes v)
      (label_cop _ _ _) hnz hh.abs hn he' hsub with ⟨ht,q,hq,hcop⟩|⟨ht,hcop⟩
  · exact Or.inl ⟨square_exact hq hcop,sub_eq_zero.mp (by rw [he,ht,mul_zero])⟩
  · rw [Int.natAbs_natCast] at hcop
    exact Or.inr ⟨square_absent hcop,sub_ne_zero.mp (by
      rw [he]; exact mul_ne_zero (by exact_mod_cast (show 0 < Δ from h.pos).ne') ht)⟩
end
end E257.Box

/- StageGcd257 -/
namespace E257.Box
open Finset CRT
open scoped Classical
noncomputable section
variable {S : Finset ℕ} {K H m B R Λ j k A s Δ C y r r' : ℕ}

theorem divides_added (B Δ C : ℕ) (w : Pick S K m) : slope B Δ C w ∣ added S K m B Δ C :=
  (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans
    (dvd_prod_of_mem (@factor S K m B Δ C) (mem_univ w))

variable (h : Selected S K H m R A B Λ s k Δ C)
include h
theorem Selected.added_pos : 0 < added S K m B Δ C :=
  prod_pos fun i _ => pow_pos (Nat.zero_lt_of_lt (h.bank.lower i)) _

theorem Selected.gcd_stage (hc : Classes S K m B Δ C r r')
    {f : ℕ → ℤ} (hr : Ready S K B R f) (hj : 1 ≤ j) (hj' : j ≤ H)
    {w : Pick S K m} (hy : At r' (modulus S K m B Δ C) y (shift B Δ C w (f j))) :
    let V := added S K m B Δ C
    let d := slope B Δ C w
    Spare V (Nat.gcd y V) ∧
      ∃ e : ℕ, Nat.gcd y V = d*e ∧ e.Coprime d ∧ e ∣ V ∧ (K+1 ≤ j → e = 1) := by
  let F := @factor S K m B Δ C
  let G := fun v => Nat.gcd y (F v)
  let V := added S K m B Δ C
  let d := slope B Δ C w
  have h1 (v) := h.gcd_one_label hc hr hj hj' hy v
  have h2 (v) : Spare (F v) (Nat.gcd y (F v)) := by
    rcases h1 v with ⟨h2,_⟩|⟨h2,_⟩
    · unfold F; rw [h2]; exact Spare.square _
    · unfold F; rw [h2]; exact Spare.one _
  have hw : G w = d := by
    rcases h1 w with ⟨he,_⟩|⟨_,hne⟩
    · exact he
    · exact (hne rfl).elim
  let e := ∏ v ∈ univ.erase w, G v
  have he : Nat.gcd y V = d*e := by
    unfold V
    rw [added,h.pair.gcd_prod]
    change (∏ v, G v) = d * e
    rw [← mul_prod_erase _ _ (mem_univ w),hw]
  refine ⟨h.pair.spare_prod y univ h2,e,he,?_,?_,?_⟩
  · apply Nat.Coprime.prod_left
    intro v hv
    exact ((h.bank.coprime v w (mem_erase.mp hv).1).pow_left 2).of_dvd_left
      (Nat.gcd_dvd_right _ _)
  · have h3 := Nat.gcd_dvd_right y V
    rw [he] at h3
    exact (dvd_mul_left _ _).trans h3
  · intro hjK
    apply prod_eq_one
    intro v hv
    rcases h1 v with ⟨_,he⟩|⟨he,_⟩
    · exact ((mem_erase.mp hv).1 (h.distinct hr hr hjK hj' hj hj' he).2.symm).elim
    · exact he

theorem Selected.modulus_pos : 0 < modulus S K m B Δ C := Nat.mul_pos h.pos h.added_pos

theorem Selected.slope_pos (w : Pick S K m) : 0 < slope B Δ C w :=
  Nat.zero_lt_of_lt (h.bank.lower w)
end
end E257.Box
