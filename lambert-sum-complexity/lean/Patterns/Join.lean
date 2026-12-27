module
public import Patterns.Bundles

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

/- The modulus bookkeeping follows Hong's Tower257 and Iterate257,
   https://doi.org/10.5281/zenodo.25645461 (CC BY 4.0), with trimmed
   prime labels, scaled classes and a fixed partition of the primes. -/
namespace Prism
open E257 Box CRT
open scoped Classical
variable {S : Finset ℕ} {K H B m R A Λ W α Δ Z s k c L M r r' y j : ℕ} {u : ℝ}
variable {T : Finset (StringAt ↥S K)}
variable {W₀ r₀ X t n : ℕ} {P : Finset ℕ} {f : ℕ → ℤ} {small : ℕ → ℕ}
namespace Bundle
variable (a : Bundle K H k L M Z W₀ r₀ t)

lemma first_dvd : W₀ ∣ a.W := by
  obtain ⟨Y,hY,_⟩ := a.growth
  exact ⟨Y,hY⟩

variable (d : Chosen S K H m R A B Λ a.W Z s α Δ)
include d

lemma growth_step (ht : T ⊆ strings ↥S K m) (hT : 0 < T.card) :
    ∃ Y : ℕ, a.W * add T m B α Δ = W₀ * Y ∧ W₀.Coprime Y ∧
    Ω Y ≤ 2*(k+1)*Fintype.card (a.Idx × ↥T) := by
  obtain ⟨Y,he,hc,hb⟩ := a.growth
  obtain ⟨hv,hp,ho⟩ := d.sizes ht
  have hY : 0 < Y := Nat.pos_of_dvd_of_pos (he ▸ dvd_mul_left _ _) a.modpos
  refine ⟨Y * add T m B α Δ,by rw [he,mul_assoc],hc.mul_right (hv.of_dvd_left a.first_dvd),?_⟩
  rw [Ω_mul hY hp,ho,Fintype.card_prod,Fintype.card_coe,mul_add 2 k,add_mul]
  exact Nat.add_le_add (hb.trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ hT)))
    (by rw [mul_one]; exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ a.pos))

lemma mid_step (ht : T ⊆ strings ↥S K m) :
    ∃ X ≤ a.W * add T m B α Δ, ∀ i : a.Idx × ↥T,
    Count (insert (label T m B α Δ i.2) (a.path i.1)) X = min (k+1) t := by
  obtain ⟨X,hX,h⟩ := a.mid
  obtain ⟨_,hp,_⟩ := d.sizes ht
  rcases lt_or_ge k t with hk|hk
  · refine ⟨_,le_rfl,?_⟩
    intro i
    have hl := d.beyond ht i.2
    have hf : ∀ p ∈ insert (label T m B α Δ i.2) (a.path i.1), p ≤ a.W * add T m B α Δ := by
      intro p hpe
      apply Nat.le_of_dvd (Nat.mul_pos a.modpos hp)
      rcases mem_insert.mp hpe with hpe|hpe
      · rw [hpe]; exact hl.2.2.2.trans (dvd_mul_left _ _)
      · exact ((bulk_dvd hpe).trans (a.line i.1).dvd).trans (dvd_mul_right _ _)
    rw [Count,filter_true_of_mem hf,card_insert_of_notMem (d.rise ht i.2 (a.line i.1).dvd),
      (a.line i.1).card,min_eq_left hk]
  refine ⟨X,hX.trans (Nat.le_mul_of_pos_right _ hp),?_⟩
  intro i
  have hn := (hX.trans_lt (d.beyond ht i.2).2.2.1).not_ge
  simpa only [Count,filter_insert,ite_eq_right hn,min_eq_right hk,
    min_eq_right (by omega : t ≤ k+1)] using h i.1

lemma append (hz : Margin K c L M u) (hm : room S K m R)
    (hr : ∀ i, Ready S K B R (a.h i)) (hf : Frame s Λ k A B S) (hk : k ≤ s) :
    ∃ b : Bundle K H (k+1) L M Z W₀ r₀ t,
      Fintype.card b.Idx = Fintype.card a.Idx * (kept S K c m R u).card ∧
      ∀ i, Ready (advance S B α Δ) K (α*B) (nextRadius K m (Fintype.card ↥S) R) (b.h i) := by
  let T := kept S K c m R u
  have ht : T ⊆ strings ↥S K m := inside
  have hp := present hz hm
  obtain ⟨r',g⟩ := d.join ht a.r
  let b : Bundle K H (k+1) L M Z W₀ r₀ t :=
    { Idx := a.Idx × ↥T
      pos := by rw [Fintype.card_prod,Fintype.card_coe]; exact Nat.mul_pos a.pos hp
      W := a.W * add T m B α Δ
      r := r'
      h := fun i j => output S K m B α Δ (a.h i.1 j) i.2.val
      path := fun i => insert (label T m B α Δ i.2) (a.path i.1)
      modpos := Nat.mul_pos a.modpos (d.sizes ht).2.1
      growth := a.growth_step d ht hp
      prev := by
        intro i j y hy
        obtain ⟨y₀,h₀⟩ := At.exists a.modpos a.r (a.h i.1 j)
        rw [← a.prev i.1 j y₀ h₀]
        have he := congrArg (fun z => Nat.gcd z W₀) (d.old g i.2 hy h₀)
        simpa only [Nat.gcd_assoc,Nat.gcd_eq_right a.first_dvd] using he
      line := fun i => d.follow hz hm g (hr i.1) hf hk (a.line i.1) i.2
      mid := a.mid_step d ht
      unique := by
        rintro ⟨i,w⟩ ⟨i',w'⟩ j j' hj hJ hj' hJ' he
        have he' := d.sz.no_cross d.hk (ht w.property) (ht w'.property) (hr i) (hr i')
          (by omega) hJ hj' hJ' d.size'.1 he
        obtain ⟨rfl,rfl⟩ := a.unique i i' j j' hj hJ hj' hJ' he'
        exact ⟨Prod.ext rfl (Subtype.ext ((hr i).separate d.hk hf hk d.sz.room hj hJ α d.hd
          (ht w.property) (ht w'.property) he)),rfl⟩
      few := d.save hz hm hr a.few }
  refine ⟨b,by change Fintype.card (a.Idx × ↥T) = _; rw [Fintype.card_prod,Fintype.card_coe],?_⟩
  have hRm : R ≤ m :=
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
      ((Nat.le_mul_of_pos_left _ (by positivity : 0 < 4*(Fintype.card ↥S * places K+1))).trans hm)
  exact fun i => (hr i.1).next hRm α Δ (ht i.2.property)

end Bundle
end Prism

end Patterns
