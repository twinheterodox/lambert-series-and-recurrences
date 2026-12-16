module

public import PrimeWords.Subsequence
public import Mathlib.Data.Finset.Basic

@[expose] public section
noncomputable section
namespace PrimeWords
open List


variable {α : Type}

/-- A block at each letter supplies either n or n+1 copies of that letter. -/
inductive Pads (n : ℕ) : List α → List α → Prop
  | nil : Pads n [] []
  | cons {l s : List α} (a : α) (m : ℕ) (hm : m = n ∨ m = n+1)
      (h : Pads n l s) : Pads n (a::l) (replicate m a ++ s)

variable {n d : ℕ} {l m a b c e s t : List α}

theorem Pads.join (h : Pads n l a) (g : Pads n m b) : Pads n (l++m) (a++b) := by
  induction h with
  | nil => exact g
  | cons x k hk _ ih =>
    rw [cons_append,append_assoc]
    exact .cons x k hk ih

def Twin (n : ℕ) (s t : List α) := ∃ l : List α, Pads n l s ∧ Pads n l t

theorem Twin.nil : Twin n ([] : List α) [] := ⟨[],.nil,.nil⟩

theorem Twin.swap (h : Twin n a b) : Twin n b a := by
  obtain ⟨l,hl,hr⟩ := h
  exact ⟨l,hr,hl⟩

theorem Twin.join (h : Twin n a b) (g : Twin n c e) : Twin n (a++c) (b++e) := by
  obtain ⟨l,h₁,h₂⟩ := h
  obtain ⟨m,g₁,g₂⟩ := g
  exact ⟨l++m,h₁.join g₁,h₂.join g₂⟩

theorem Twin.single (n : ℕ) (a : α) : Twin n (replicate n a) (replicate (n+1) a) := by
  refine ⟨[a],?_,?_⟩
  · simpa using Pads.cons a n (.inl rfl) (Pads.nil (n:=n))
  · simpa using Pads.cons a (n+1) (.inr rfl) (Pads.nil (n:=n))

variable [DecidableEq α]

/-- Two pairs of blocks have a common left multiple up to the required degree. -/
theorem Twin.common (h : Twin n a b) (g : Twin n c e) (d : ℕ) :
    ∃ u v x y : List α, Twin n u v ∧ Twin n x y ∧ Match d (u++a) (x++c) ∧
      Match d (v++b) (y++e) := by
  induction d with
  | zero => exact ⟨[],[],[],[],.nil,.nil,.zero _ _,.zero _ _⟩
  | succ d ih =>
    obtain ⟨u,v,x,y,F,G,P,Q⟩ := ih
    exact ⟨(x++c)++u,(y++e)++v,(u++a)++x,(v++b)++y,
      (G.join g).join F,(F.join h).join G,by simpa only [append_assoc] using P.comm.symm,
      by simpa only [append_assoc] using Q.comm.symm⟩

def Fraction (n d : ℕ) (s t : List α) :=
  ∃ a b c e, Twin n a b ∧ Twin n c e ∧ Match d (a++s) c ∧ Match d (b++t) e

theorem Fraction.join (h : Fraction n d a b) (g : Fraction n d c e) :
    Fraction n d (a++c) (b++e) := by
  obtain ⟨i,j,k,r,U,V,h₁,h₂⟩ := h
  obtain ⟨o,p,q,w,S,T,g₁,g₂⟩ := g
  obtain ⟨u,v,x,y,F,G,P,Q⟩ := V.common S d
  refine ⟨u++i,v++j,x++q,y++w,F.join U,G.join T,?_,?_⟩
  · have H := (((h₁.left u).trans P).right c)
    rw [append_assoc x o c] at H
    simpa only [append_assoc] using H.trans (g₁.left x)
  · have H := (((h₂.left v).trans Q).right e)
    rw [append_assoc y p e] at H
    simpa only [append_assoc] using H.trans (g₂.left y)


theorem Fraction.swap (h : Fraction n d s t) : Fraction n d t s := by
  obtain ⟨i,j,k,r,U,V,h₁,h₂⟩ := h
  exact ⟨j,i,r,k,U.swap,V.swap,h₂,h₁⟩

theorem Fraction.left (n d : ℕ) (s : List α) : Fraction n d s [] := by
  induction s with
  | nil => exact ⟨[],[],[],[],.nil,.nil,.refl _ _,.refl _ _⟩
  | cons a s ih =>
    have P := Twin.single n a
    obtain ⟨l,H,_⟩ := Twin.single n a
    have F : Fraction n d [a] [] := by
      refine ⟨replicate n a,replicate n a,replicate (n+1) a,replicate n a,⟨l,H,H⟩,P.swap,?_,?_⟩
      · rw [← replicate_succ']
        exact .refl _ _
      · rw [append_nil]
        exact .refl _ _
    exact F.join ih

theorem Twin.balance (h : Twin n a b) (d : ℕ) :
    ∃ x y, Twin n x y ∧ Match d (x++a) (y++b) := by
  induction d with
  | zero => exact ⟨[],[],.nil,.zero _ _⟩
  | succ d ih =>
    obtain ⟨x,y,g,m⟩ := ih
    exact ⟨(y++b)++x,(x++a)++y,(g.join h).swap.join g,
      by simpa only [append_assoc] using m.comm.symm⟩

/-- Prefixes with synchronized block colors can mask any two ordered suffixes. -/
theorem mask_pair (n d : ℕ) (s t : List α) :
    ∃ l a b, Pads n l a ∧ Pads n l b ∧ Match d (a++s) (b++t) := by
  have F := (Fraction.left n d s).join (Fraction.left n d t).swap
  rw [append_nil,nil_append] at F
  obtain ⟨i,j,k,r,U,V,h₁,h₂⟩ := F
  obtain ⟨x,y,g,m⟩ := V.balance d
  obtain ⟨l,p,q⟩ := g.join U
  exact ⟨l,x++i,y++j,p,q, by simpa only [append_assoc] using
    ((h₁.left x).trans m).trans (h₂.left y).symm⟩

/-- All of a finite family can be synchronized. -/
theorem mask_family {ι : Type} (S : Finset ι) (n d : ℕ) (w : ι → List α) :
    ∃ l z, ∀ i ∈ S, ∃ a, Pads n l a ∧ Match d (a++w i) z := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨[],[],by simp⟩
  | @insert i S _ ih =>
    obtain ⟨l,z,h⟩ := ih
    have base (l : List α) : ∃ a, Pads n l a := by
      induction l with
      | nil => exact ⟨[],.nil⟩
      | cons c l ih =>
        obtain ⟨a,ha⟩ := ih
        exact ⟨_,.cons c n (.inl rfl) ha⟩
    obtain ⟨a,ha⟩ := base l
    obtain ⟨m,b,c,hb,hc,p⟩ := mask_pair n d (a++w i) z
    refine ⟨m++l,c++z,?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact ⟨_,hb.join ha,by rw [append_assoc]; exact p⟩
    obtain ⟨v,hv,e⟩ := h j hj
    exact ⟨_,hc.join hv,by rw [append_assoc]; exact e.left c⟩

end PrimeWords
