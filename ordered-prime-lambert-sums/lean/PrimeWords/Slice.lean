module

public import PrimeWords.Marks

@[expose] public section
noncomputable section
namespace PrimeWords
open Finset

namespace ArrayData
open Screen

variable {s K H : ℕ} (A : ArrayData s K H)

variable {A} {m m' : Fin s → ℕ} {d r P P' Y Y' L k : ℕ}

theorem Trial.stock (h : A.Trial d r P Y L m)
    (hk : 0 < k) (hu : k ≤ H) (i : Fin s) :
    (m i+k).primeFactors ∩ A.stock = A.visible k i := by
  obtain ⟨_,_,ha,_⟩ := h.witness
  exact ha.read hk hu i

theorem Trial.compare (h : A.Trial d r P Y L m) (g : A.Trial d r P' Y' L m')
    (k) (i : Fin s) : m i+k ≡ m' i+k [MOD A.root^d] := by
  obtain ⟨_,hn,ha,_⟩ := h.witness
  obtain ⟨_,hn',ha',_⟩ := g.witness
  exact (ha.transfer ha' (hn.trans hn'.symm) i).add_right k

theorem Trial.common (h : A.Trial d r P Y L m)
    {i j : Fin s} (he : A.r.proj k i = A.r.proj k j) :
    A.q i*(m i+k) = A.q j*(m j+k) := by
  obtain ⟨_,_,ha,_⟩ := h.witness
  rw [← ha.eval,← ha.eval,A.shift_eq,A.shift_eq,he]

theorem Trial.eq_dvd (h : A.Trial d r P Y L m)
    {i j : Fin s} (he : A.r.proj k i = A.r.proj k j)
    {b : ℕ} (hb : b.Coprime A.root) : b ∣ m i+k ↔ b ∣ m j+k := by
  rw [← (hb.of_dvd (dvd_refl _) (A.dvd_root i)).dvd_mul_left,h.common he,
    (hb.of_dvd (dvd_refl _) (A.dvd_root j)).dvd_mul_left]

theorem Trial.location (h : A.Trial d r P Y L m) (hp : A.Place P)
    {i : Fin s} (hk : K < k) (hu : k ≤ H)
    {p} (pr : p ∈ P.primeFactors) (hd : p ∣ m i+k) :
    k = K+1 ∧ i = A.r.c := by
  obtain ⟨n,_,ha,hb⟩ := h.witness
  have hw := (Nat.mem_primeFactors.mp pr).2.1
  have hn : p ∣ n+A.point := (hb.dvd_iff (hw.trans (dvd_pow_self _ (by omega)))).mpr hw
  have hm : p ∣ n+A.shift k i := by rw [ha.eval];exact dvd_mul_of_dvd_right hd _
  have he := (Nat.modEq_zero_iff_dvd.mpr hm).trans (Nat.modEq_zero_iff_dvd.mpr hn).symm
  have ht := hp.2 p pr
  have hlt : A.topShift < p := by unfold floorPrime at ht;omega
  exact A.point_unique hk ((he.add_left_cancel' _).eq_of_lt_of_lt
    ((A.shift_bound hu _).trans_lt hlt) ((A.shift_bound A.range _).trans_lt hlt))

theorem Trial.target (h : A.Trial d r P Y L m) (hp : A.Place P)
    {e : ℕ} (hd : e ∣ P^(d+2)) : e ∣ m A.r.c + (K+1) ↔ e ∣ P := by
  obtain ⟨_,_,ha,hb⟩ := h.witness
  unfold point at hb
  rw [ha.eval] at hb
  have co := ((hp.free A.r.c).symm.pow_left (d+2)).of_dvd hd (dvd_refl _)
  rw [← co.dvd_mul_left]
  exact hb.dvd_iff hd

theorem Trial.support (h : A.Trial d r P Y L m) (hp : A.Place P) :
    P.primeFactors ⊆ (m A.r.c + (K+1)).primeFactors :=
  Nat.primeFactors_mono ((h.target hp (dvd_pow_self _ (by omega))).mpr (dvd_refl _)) (by omega)

theorem Trial.late (h : A.Trial d r P Y L m) (hp : A.Place P)
    (budget : #A.stock + #P.primeFactors ≤ H) {i : Fin s} (hk : K < k)
    (hn : ¬(k = K+1 ∧ i = A.r.c)) :
    #(m i+k).primeFactors ≤ 301*(L+k+1) := by
  let y := m i+k
  let F := outside (A.base d P) y
  have hf : #F ≤ 300*(L+k+1) := h.cost k (by omega) i
  rcases le_or_gt k H with hu|hu
  · have sub : y.primeFactors ⊆ F := by
      intro p h₁
      obtain ⟨pr,dv,_⟩ := Nat.mem_primeFactors.mp h₁
      refine mem_filter.mpr ⟨h₁,fun he => ?_⟩
      rcases (A.base_iff hp d pr).mp he with g|g
      · have e := h.stock (by omega : 0 < k) hu i
        rw [A.empty hk hu] at e
        exact notMem_empty p (e ▸ mem_inter.mpr ⟨h₁,g⟩)
      exact hn (h.location hp hk hu g dv)
    exact (card_le_card sub).trans (by omega)
  have sub : y.primeFactors ⊆ F ∪ (A.stock ∪ P.primeFactors) := by
    intro p he
    by_cases g : p ∣ A.base d P
    · exact mem_union_right _ (mem_union.mpr ((A.base_iff hp d (Nat.mem_primeFactors.mp he).1).mp g))
    exact mem_union_left _ (mem_filter.mpr ⟨he,g⟩)
  refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
  have := (card_union_le _ _).trans budget
  omega


end ArrayData

end PrimeWords
