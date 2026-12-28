module
public import Carries.Definitions
public import Carries.Rationals

@[expose] public section

noncomputable section
namespace Carries
open Filter Topology Finset

open scoped Classical

variable {α : Type*} {D J : ℕ} {u v : Cut} {t : Cut → α}

/-- Read the table at the gcd of the residue and the modulus. -/
def part (D : ℕ) (hd : 0 < D) (u : Cut) := Nat.gcd (rep D hd u) D

lemma part_dvd (hd : 0 < D) (u) : part D hd u ∣ D := Nat.gcd_dvd_right _ _

lemma part_pos (hd : 0 < D) (u) : 0 < part D hd u :=
  Nat.pos_of_dvd_of_pos (part_dvd hd u) hd

lemma part_iff (hd : 0 < D) {d : ℕ} (h : d ∣ D) (u) : d ∣ part D hd u ↔ Hits d u := by
  have hh := Nat.pos_of_dvd_of_pos h hd
  rw [hits_cyl d ((same_rep hd u).mono hd h),hits_nat hh]
  exact ⟨fun a => a.trans (Nat.gcd_dvd_left _ _),fun a => Nat.dvd_gcd a h⟩

lemma part_hits (hd : 0 < D) (u) : Hits (part D hd u) u :=
  (part_iff hd (part_dvd hd u) u).mp dvd_rfl

lemma part_val (hd : 0 < D) : Val D (part D hd) := by
  intro u v he
  exact Nat.dvd_antisymm
    ((part_iff hd (part_dvd hd u) v).mpr ((he _ (part_dvd hd u)).mp (part_hits hd u)))
    ((part_iff hd (part_dvd hd v) u).mpr ((he _ (part_dvd hd v)).mpr (part_hits hd v)))

lemma Val.at_part (ht : Val D t) (hd : 0 < D) (u) : t u = t (part D hd u) := by
  apply ht
  intro d h
  rw [hits_nat (Nat.pos_of_dvd_of_pos h hd),part_iff hd h]

def coef [AddCommGroup α] (f : ℕ → α) (n : ℕ) : α :=
  f n - ∑ d ∈ n.properDivisors.attach, coef f d.val
termination_by n
decreasing_by exact (Nat.mem_properDivisors.mp d.property).2

lemma coef_sum [AddCommGroup α] (f : ℕ → α) (n : ℕ) (hn : 0 < n) :
    ∑ d ∈ n.divisors, coef f d = f n := by
  rw [← Nat.cons_self_properDivisors hn.ne',sum_cons,coef,
    sum_attach n.properDivisors (coef f),sub_add_cancel]

lemma Val.expand [AddCommGroup α] (ht : Val D t) (hd : 0 < D) :
    ∃ f : ℕ → α, t = table D f := by
  let f := fun d : ℕ => t d
  refine ⟨coef f,funext fun u => ?_⟩
  have he : (D.divisors.filter fun d => Hits d u) = (part D hd u).divisors := by
    apply Finset.ext
    intro d
    rw [mem_filter,Nat.mem_divisors,Nat.mem_divisors]
    exact ⟨fun h => ⟨(part_iff hd h.1.1 u).mpr h.2,(part_pos hd u).ne'⟩,fun h =>
      ⟨⟨h.1.trans (part_dvd hd u),hd.ne'⟩,(part_iff hd (h.1.trans (part_dvd hd u)) u).mp h.1⟩⟩
  unfold table
  rw [← sum_filter,he,coef_sum f _ (part_pos hd u)]
  exact ht.at_part hd u

end Carries
