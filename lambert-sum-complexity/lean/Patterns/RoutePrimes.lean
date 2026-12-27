module
public import Patterns.Kept

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

namespace Prism
open E257 Box CRT
open scoped Classical
variable {S : Finset ℕ} {K H B m R A Λ W α Δ Z s k c L M r r' y j : ℕ} {u : ℝ}
variable {T : Finset (StringAt ↥S K)}
variable {W₀ r₀ X t n : ℕ} {P : Finset ℕ} {f : ℕ → ℤ} {small : ℕ → ℕ}

def bulk (P : Finset ℕ) := ∏ p ∈ P, p

def Count (P : Finset ℕ) (X : ℕ) := (P.filter (· ≤ X)).card

structure Route (K H k M Z W r : ℕ) (small : ℕ → ℕ) (P : Finset ℕ) (f : ℕ → ℤ) : Prop where
  card : P.card = k
  dvd : bulk P ∣ W
  affine : ∀ j : ℕ, f j = f 0 + (bulk P:ℤ)*j
  read : ∀ j, 1 ≤ j → j ≤ H → ∀ y, At r W y (f j) →
    Spare W (Nat.gcd y W) ∧ ∃ E : Finset ℕ, P ⊆ E ∧ E.card ≤ k*2^M ∧
      (∀ p ∈ E, Nat.Prime p ∧ Z < p ∧ p ∣ W) ∧ Nat.gcd y W = small j * bulk E ∧
      (K < j → E = P)

lemma bulk_dvd {p : ℕ} (hp : p ∈ P) : p ∣ bulk P :=
  dvd_prod_of_mem (fun z => z) hp

namespace Chosen
variable (d : Chosen S K H m R A B Λ W Z s α Δ)
include d

lemma beyond (ht : T ⊆ strings ↥S K m) (w : ↥T) :
    let p := label T m B α Δ w
    Nat.Prime p ∧ Z < p ∧ W < p ∧ p ∣ add T m B α Δ := by
  have h : α ≤ label T m B α Δ w := Nat.le_add_right _ _
  exact ⟨d.labels _ (ht w.property), d.size'.2.2.2.1.trans_le h,
    d.size'.2.1.trans_lt (d.size'.2.2.1.trans_le h),
    (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0)).trans
      (dvd_prod_of_mem (fun v => label T m B α Δ v ^ 2) (mem_univ w))⟩

lemma rise (ht : T ⊆ strings ↥S K m) (w : ↥T) (hp : bulk P ∣ W) :
    label T m B α Δ w ∉ P :=
  fun h => (d.beyond ht w).2.2.1.not_ge (Nat.le_of_dvd d.hw ((bulk_dvd h).trans hp))

lemma list (ht : T ⊆ strings ↥S K m) (D : Finset ↥T) :
    bulk (D.image (label T m B α Δ)) = ∏ v ∈ D, label T m B α Δ v := by
  unfold bulk
  exact prod_image (fun v _ w _ h => Subtype.ext (d.inj (ht v.property) (ht w.property) h))

lemma follow (hz : Margin K c L M u) (hm : room S K m R)
    (g : Joined (kept S K c m R u) m B α Δ W r r') (hr : Ready S K B R f)
    (h : Frame s Λ k A B S) (hk : k ≤ s) (q : Route K H k M Z W r small P f)
    (w : ↥(kept S K c m R u)) :
    let D := kept S K c m R u
    Route K H (k+1) M Z (W*add D m B α Δ) r' small
      (insert (label D m B α Δ w) P) (fun j => output S K m B α Δ (f j) w.val) := by
  intro D
  let b := label D m B α Δ
  let V := add D m B α Δ
  have hnew := d.rise g.inside w q.dvd
  have hmul : bulk (insert (b w) P) = b w * bulk P := prod_insert hnew
  have hco := (d.sizes g.inside).1
  constructor
  · rw [card_insert_of_notMem hnew,q.card]
  · rw [hmul,mul_comm]
    exact Nat.mul_dvd_mul q.dvd (d.beyond g.inside w).2.2.2
  · intro j
    rw [d.out (g.inside w.property),d.out (g.inside w.property),hmul,q.affine j,Nat.cast_mul]
    unfold b label
    ring
  intro j hj hj' y hy
  obtain ⟨y₀,h₀⟩ := At.exists d.hw r (f j)
  have ho := d.old g w hy h₀
  obtain ⟨h₁,E,hp,he,hp',heq,hl⟩ := q.read j hj hj' y₀ h₀
  obtain ⟨h₂,heq'⟩ := d.exact g hr hj hj' (w:=w) hy
  let F := seen D m B α Δ (f j) (output S K m B α Δ (f j) w.val)
  have hw : w ∈ F := mem_filter.mpr ⟨mem_univ _,rfl⟩
  have hf : F.card ≤ 2^M := by
    rcases le_or_gt j K with hjK|hjK
    · exact (d.fibre hz hm hr hj hjK).1 w
    · unfold F
      rw [d.late g.inside hr h hk hjK hj',card_singleton]
      exact Nat.one_le_pow _ _ (by decide)
  have hdis : Disjoint E (F.image b) := by
    apply disjoint_left.mpr
    intro p hpe hpb
    obtain ⟨v,_,rfl⟩ := mem_image.mp hpb
    exact (d.beyond g.inside v).2.2.1.not_ge (Nat.le_of_dvd d.hw (hp' _ hpe).2.2)
  rw [hco.gcd_mul,ho]
  refine ⟨h₁.mul h₂ (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _),E ∪ F.image b,
    insert_subset (mem_union_right _ (mem_image_of_mem b hw)) (hp.trans subset_union_left),?_,?_,?_,?_⟩
  · rw [card_union_of_disjoint hdis,add_mul,one_mul]
    exact Nat.add_le_add he (card_image_le.trans hf)
  · intro p hpE
    rcases mem_union.mp hpE with he|he
    · exact ⟨(hp' _ he).1,(hp' _ he).2.1,(hp' _ he).2.2.trans (dvd_mul_right _ _)⟩
    obtain ⟨v,_,rfl⟩ := mem_image.mp he
    obtain ⟨h₃,h₄,_,h₅⟩ := d.beyond g.inside v
    exact ⟨h₃,h₄,h₅.trans (dvd_mul_left _ _)⟩
  · have hbe : bulk (E ∪ F.image b) = bulk E * bulk (F.image b) := prod_union hdis
    rw [hbe,d.list g.inside F,heq,heq',mul_assoc]
  · intro hjK
    rw [hl hjK,show F = {w} from d.late g.inside hr h hk hjK hj' w,image_singleton,
      union_singleton]

end Chosen
end Prism

end Patterns
