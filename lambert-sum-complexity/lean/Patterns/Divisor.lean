module
public import Patterns.Difference

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

namespace Layer
open scoped Classical
open E257 Real
variable {Z Y : ℝ} {B V P Q : Finset ℕ} {a R r : ℕ} {f : ℕ → ℤ}

theorem avail.sub (h : avail Z B V) (hU : P ⊆ V) : avail Z B P :=
  fun p hp => h p (hU hp)
theorem avail.union (h : avail Z B V) (hU : avail Z B P) : avail Z B (V ∪ P) :=
  fun p hp => (mem_union.mp hp).elim (h p) (hU p)

theorem avail.prod_pos (h : avail Z B V) : 0 < ∏ p ∈ V, p :=
  Finset.prod_pos fun p hp => (h p hp).1.pos

theorem avail.factors (h : avail Z B V) : (∏ p ∈ V, p).primeFactors = V :=
  Nat.primeFactors_prod fun p hp => (h p hp).1

theorem avail.sqfree (h : avail Z B V) : Squarefree (∏ p ∈ V, p) := by
  simpa only [h.factors] using Nat.squarefree_prod_primeFactors (∏ p ∈ V, p)

theorem avail.free (h : avail Z B V) (p : ℕ) (hp : p.Prime) (hd : p ∣ ∏ q ∈ V, q) :
    Z < p ∧ p ∉ B := by
  apply (h p _).2
  rw [← h.factors]
  exact Nat.mem_primeFactors.mpr ⟨hp,hd,h.prod_pos.ne'⟩

theorem avail.coprime (h : avail Z B V) (ha : 0 < a) (haz : (a:ℝ) ≤ Z) :
    a.Coprime (∏ p ∈ V, p) := by
  apply Nat.coprime_of_dvd
  intro p hp hpa hd
  exact (h.free p hp hd).1.not_ge ((Nat.cast_le.mpr (Nat.le_of_dvd ha hpa)).trans haz)

theorem avail.expand (h : avail Z B V) (ha : 0 < a) (haz : (a:ℝ) ≤ Z) :
    contribution f (a * ∏ p ∈ V, p) = ∑ W ∈ V.powerset, coeff f a W := by
  let n := ∏ p ∈ V, p
  have hn : 0 < n := h.prod_pos
  have dvd (W) (hw : W ∈ V.powerset) : (∏ p ∈ W, p) ∣ n :=
    prod_dvd_prod_of_subset _ _ _ (mem_powerset.mp hw)
  rw [contribution]
  unfold coeff
  rw [← sum_product']
  symm
  refine sum_bij (fun u _ => u.2 * ∏ p ∈ u.1, p) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨W,d⟩ hw
    obtain ⟨hw,hd⟩ := mem_product.mp hw
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul (Nat.mem_divisors.mp hd).1 (dvd W hw),
      (Nat.mul_pos ha hn).ne'⟩
  · rintro ⟨W,d⟩ hw ⟨U,e⟩ hu he
    obtain ⟨hw,hd⟩ := mem_product.mp hw
    obtain ⟨hu,he'⟩ := mem_product.mp hu
    change d * (∏ p ∈ W, p) = e * (∏ p ∈ U, p) at he
    have dc := (h.coprime ha haz).of_dvd_left (Nat.mem_divisors.mp hd).1
    have ec := (h.coprime ha haz).of_dvd_left (Nat.mem_divisors.mp he').1
    have hde : d = e := dvd_antisymm
      ((dc.of_dvd_right (dvd U hu)).dvd_of_dvd_mul_right (he ▸ dvd_mul_right d _))
      ((ec.of_dvd_right (dvd W hw)).dvd_of_dvd_mul_right (he.symm ▸ dvd_mul_right e _))
    subst e
    have hw' := congrArg Nat.primeFactors (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_mem_divisors hd) he)
    rw [(h.sub (mem_powerset.mp hw)).factors,(h.sub (mem_powerset.mp hu)).factors] at hw'
    change W = U at hw'
    rw [hw']
  · intro k hk
    obtain ⟨d,e,hd,he,hde⟩ := Nat.dvd_mul.mp (Nat.mem_divisors.mp hk).1
    have hs : e.primeFactors ⊆ V := h.factors ▸ Nat.primeFactors_mono he hn.ne'
    refine ⟨(e.primeFactors,d),mem_product.mpr
      ⟨mem_powerset.mpr hs,Nat.mem_divisors.mpr ⟨hd,ha.ne'⟩⟩,?_⟩
    change d * (∏ p ∈ e.primeFactors, p) = k
    rw [Nat.prod_primeFactors_of_squarefree (h.sqfree.squarefree_of_dvd he)]
    exact hde

theorem Limit.reduce (hl : Limit f R Z B Y r) (h : avail Z B V) (ha : a ∈ Icc 1 R)
    (haz : (a:ℝ) ≤ Z) (hy : (↑(a * ∏ p ∈ V, p) : ℝ) ≤ Y) :
    contribution f (a * ∏ p ∈ V, p) = minor (coeff f a) r V := by
  have hap : 0 < a := (mem_Icc.mp ha).1
  rw [h.expand hap haz,minor]
  symm
  refine sum_subset (filter_subset _ _) ?_
  intro W hw hne
  apply sum_eq_zero
  intro d hd
  by_contra hf
  have hd' := Nat.le_of_dvd hap (Nat.mem_divisors.mp hd).1
  have hw' := mem_powerset.mp hw
  have hle := Nat.le_of_dvd h.prod_pos (prod_dvd_prod_of_subset _ _ (fun p => p) hw')
  exact hne (mem_filter.mpr ⟨hw,hl W ⟨h.sub hw',d,mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hd,
    hd'.trans (mem_Icc.mp ha).2⟩,(Nat.cast_le.mpr (Nat.mul_le_mul hd' hle)).trans hy,hf⟩⟩)

theorem Limit.mix {c : ℕ → Fin r} {T : Grid r} (hl : Limit f R Z B Y r)
    (h : inside c P T) (hp : avail Z B P) (hq : avail Z B Q) (hd : Disjoint P Q)
    (ha : a ∈ Icc 1 R) (haz : (a:ℝ) ≤ Z)
    (hy : ∀ x, (↑(a * (∏ p ∈ row T x, p) * ∏ p ∈ Q, p) : ℝ) ≤ Y) :
    (∑ x : Corner r, orientation x * contribution f
      (a * (∏ p ∈ row T x, p) * ∏ p ∈ Q, p)) = eval (coeff f a) c P T := by
  rw [← mixed _ h hd]
  refine sum_congr rfl fun x _ => congrArg (orientation x * ·) ?_
  have hd' := hd.mono_left (h.sub x)
  have hh := hy x
  rw [mul_assoc,← prod_union hd'] at hh ⊢
  exact hl.reduce ((hp.sub (h.sub x)).union hq) ha haz hh

end Layer

end Patterns
