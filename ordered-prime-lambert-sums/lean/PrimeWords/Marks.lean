module

public import PrimeWords.Starts

@[expose] public section
noncomputable section
namespace PrimeWords
open Finset

namespace ArrayData
open Screen

variable {s K H : ℕ} (A : ArrayData s K H)

def floorPrime := A.topShift + A.D + A.stock.sup id
def Place (P : ℕ) := 0 < P ∧ ∀ p ∈ P.primeFactors, A.floorPrime < p
def base (d P : ℕ) := A.modulus d * P^(d+2)

theorem below (p) (hp : p ∈ A.stock) : p ≤ A.floorPrime :=
  (le_sup (f:=id) hp).trans (Nat.le_add_left ..)

theorem Place.apart {A : ArrayData s K H} {P p : ℕ} (h : A.Place P)
    (hp : p ∈ P.primeFactors) : p ∉ A.stock :=
  fun he => (h.2 _ hp).not_ge (A.below _ he)

theorem Place.prime {A : ArrayData s K H} {P p : ℕ} (h : A.Place P)
    (hp : p.Prime) (hd : p ∣ P) : p ∈ P.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨hp,hd,h.1.ne'⟩

theorem Place.free {A : ArrayData s K H} {P : ℕ} (h : A.Place P) (i) :
    (A.q i).Coprime P := by
  apply Nat.coprime_of_dvd'
  intro p hp hq hd
  exact (h.apart (h.prime hp hd) ((A.root_iff hp).mp (hq.trans (A.dvd_root i)))).elim

theorem base_iff {P p : ℕ} (h : A.Place P) (d : ℕ) (hp : p.Prime) :
    p ∣ A.base d P ↔ p ∈ A.stock ∨ p ∈ P.primeFactors := by
  rw [base,hp.dvd_mul,A.modulus_iff d hp]
  exact or_congr_right ⟨fun hv => h.prime hp (hp.dvd_of_dvd_pow hv),
    fun hv => (Nat.mem_primeFactors.mp hv).2.1.trans (dvd_pow_self _ (by omega))⟩

theorem mark_class {P : ℕ} (h : A.Place P) (d r : ℕ) :
    ∃ b, ∀ n, n ≡ b [MOD A.base d P] →
      n ≡ r [MOD A.modulus d] ∧ n+A.point ≡ P [MOD P^(d+2)] := by
  have he : (A.modulus d).Coprime P := by
    apply Nat.coprime_of_dvd'
    intro p hp hd hf
    exact (h.apart (h.prime hp hf) ((A.modulus_iff d hp).mp hd)).elim
  let M := P^(d+2)
  have hp : 0 < M := pow_pos h.1 _
  obtain ⟨b,hb,hb'⟩ := Nat.chineseRemainder (he.pow_right (d+2)) r (neg M A.point+P)
  refine ⟨b,fun n hn => ⟨(hn.of_dvd (dvd_mul_right ..)).trans hb,?_⟩⟩
  have hx := (hn.of_dvd (dvd_mul_left ..)).trans hb'
  apply (hx.add_right A.point).trans
  rw [add_right_comm]
  have hu : M ∣ neg M A.point+A.point := (neg_eq hp).mp (Nat.mod_eq_of_lt (neg_lt _ _ hp))
  simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr hu).add_right P

structure Trial (d r P Y L : ℕ) (m : Fin s → ℕ) : Prop where
  witness : ∃ n, n ≡ r [MOD A.modulus d] ∧ A.Starts n m ∧
    n+A.point ≡ P [MOD P^(d+2)]
  cost : ∀ k, 0 < k → ∀ i, #(outside (A.base d P) (m i+k)) ≤ 300*(L+k+1)
  avoid : ∀ k, 0 < k → k ≤ H → ∀ i, ∀ p ∈ outside (A.base d P) (m i+k),
    p ≤ 2*s*H ∨ Y < p

theorem trials {L : ℕ} (hl : s ≤ 2^L) (d : ℕ) :
    ∃ r, ∀ P, A.Place P → ∀ Y, ∃ m, A.Trial d r P Y L m := by
  have hs : 1 ≤ s := (Nat.zero_le _).trans_lt A.r.c.isLt
  obtain ⟨r,hr⟩ := A.start_class d
  refine ⟨r,fun P h Y => ?_⟩
  obtain ⟨b,hb⟩ := A.mark_class h d r
  have hw : 0 < A.base d P := Nat.mul_pos (A.modulus_pos _) (pow_pos h.1 _)
  let F := fun k => univ.image (A.shift k)
  have size (k) (_ : 0 < k) : #(F k) ≤ s :=
    card_image_le.trans (by simp)
  have rang (k) (hk : 0 < k) (x) (hx : x ∈ F k) : 0 < x ∧ x ≤ A.size*(k+1) := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact ⟨A.shift_pos k hk i,A.shift_size _ _⟩
  obtain ⟨n,hn,ok⟩ := joint F hs hl hw b H Y A.size size rang
  obtain ⟨he,hp⟩ := hb n hn
  obtain ⟨m,hm⟩ := hr n he
  have sub (k) (hk : 0 < k) (i) :
      outside (A.base d P) (m i+k) ⊆ outside (A.base d P) (n+A.shift k i) := by
    rw [hm.eval]
    exact filter_subset_filter _ (Nat.primeFactors_mono (dvd_mul_left _ _)
      (Nat.mul_pos (A.positive i) (Nat.add_pos_right _ hk)).ne')
  exact ⟨m,⟨n,he,hm,hp⟩,
    fun k hk i => (card_le_card (sub k hk i)).trans
      (ok k hk _ (mem_image_of_mem _ (mem_univ i))).1,
    fun k hk hu i p h' => (ok k hk _ (mem_image_of_mem _ (mem_univ i))).2 hu p (sub k hk i h')⟩


end ArrayData

end PrimeWords
