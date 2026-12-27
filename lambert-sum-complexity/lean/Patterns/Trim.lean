module
public import Patterns.BalancedChoices

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

namespace Prism
open E257.Box
open scoped Classical
variable {ι : Type*} [Fintype ι] {K c m R : ℕ} {u : ℝ}

def full (ι : Type*) [Fintype ι] (K c m : ℕ) : Finset (StringAt ι K) :=
  Fintype.piFinset fun p => choices ι m (size c p)

def good (c m R : ℕ) (u : ℝ) (s : StringAt ι K) :=
  balanced K c u (fun i => (s i).1) ∧ ∀ i, error (s i).2 (m-2*R)

def trim (ι : Type*) [Fintype ι] (K c m R : ℕ) (u : ℝ) : Finset (StringAt ι K) :=
  (full ι K c m).filter (good c m R u)

lemma subset : full ι K c m ⊆ strings ι K m := by
  intro s hs
  apply mem_strings.mpr
  intro p
  obtain ⟨hx,hy⟩ := mem_product.mp (Fintype.mem_piFinset.mp hs p)
  exact mem_product.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp hx).1,(mem_Icc.mp hx).2.trans
    (Int.ofNat_le.mpr (bounds _ _).2)⟩,hy⟩

lemma full_card (ι : Type*) [Fintype ι] (K c m : ℕ) :
    (full ι K c m).card =
      (samples (size (K:=K) c)).card * (2*m+1)^(Fintype.card ι*places K) := by
  unfold full samples
  simp only [Fintype.card_piFinset,choices,card_product,prod_mul_distrib,cube_card,
    prod_const,card_univ,count_places,pow_mul]

lemma full_pos (ι : Type*) [Fintype ι] (K c m : ℕ) : 0 < (full ι K c m).card := by
  apply card_pos.mpr
  refine ⟨fun _ => (1,fun _ => 0),Fintype.mem_piFinset.mpr (fun p => mem_product.mpr
    ⟨mem_Icc.mpr ⟨le_rfl,?_⟩,cube_iff.mpr (by intro i; simp)⟩)⟩
  change (1:ℤ) ≤ size c p
  exact_mod_cast (show 1 ≤ size c p from (bounds c p).1)

lemma sample_mem {σ : Type*} [Fintype σ] {h : σ → ℕ} {x : σ → ℤ} (hx : x ∈ samples h) :
    ∀ i, x i ∈ Icc (1:ℤ) (h i) := Fintype.mem_piFinset.mp hx

theorem cost (ι : Type*) [Fintype ι] (hz : Feasible K c u)
    (hm : 4*(Fintype.card ι*places K+1)*(2*R) ≤ m) :
    (full ι K c m).card ≤ 4*(trim ι K c m R u).card := by
  obtain ⟨T,hT,hs,hb⟩ := enough hz
  let U : Finset (Place K → ι → ℤ) := Fintype.piFinset fun _ => cube ι (m-2*R)
  have hU : U.card = (2*(m-2*R)+1)^(Fintype.card ι*places K) := by
    simp only [U,Fintype.card_piFinset,cube_card,prod_const,card_univ,count_places,pow_mul]
  let f := fun w : (Place K → ℤ) × (Place K → ι → ℤ) =>
    (fun i => (w.1 i,w.2 i))
  have hf : Function.Injective f := by
    intro x y he
    exact Prod.ext (funext fun i => congrArg Prod.fst (congrFun he i))
      (funext fun i => congrArg Prod.snd (congrFun he i))
  have hsub : (T ×ˢ U).image f ⊆ trim ι K c m R u := by
    intro z hz
    obtain ⟨⟨x,v⟩,hw,rfl⟩ := mem_image.mp hz
    obtain ⟨hx,hv⟩ := mem_product.mp hw
    have he : ∀ i, error (v i) (m-2*R) :=
      fun i => cube_iff.mp (Fintype.mem_piFinset.mp hv i)
    apply mem_filter.mpr
    have hh : ∀ i, x i ∈ Icc (1:ℤ) (size c i) := sample_mem (hs hx)
    refine ⟨Fintype.mem_piFinset.mpr fun i => mem_product.mpr
      ⟨hh i,cube_iff.mpr ?_⟩,hb x hx,he⟩
    exact fun j => (he i j).trans (Int.ofNat_le.mpr (Nat.sub_le _ _))
  have hc := card_le_card hsub
  rw [card_image_of_injective _ hf,card_product,hU] at hc
  rw [full_card]
  have hr := overlap m (2*R) _ hm
  nlinarith [Nat.mul_le_mul hT hr]

end Prism

end Patterns
