module
public import Multiplicity.Lift

@[expose] public section
namespace Multiplicity.Primes
open Finset E257.Sieve Real
noncomputable section

variable {X W J h e r j d x y m : ℕ} {S : Finset ℕ} {i : Row} {T : ℝ}

def part (m j x : ℕ) := 2*j*(x%m)/m

theorem part_lt (hm : 0 < m) (hj : 0 < j) (x : ℕ) : part m j x < 2*j :=
  (Nat.div_lt_iff_lt_mul hm).mpr (Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ hm) (by positivity))

theorem part_eq (hj : 0 < j) (hh : 2*j*x ≡ 2*j*y [MOD m])
    (he : part m j x = part m j y) : x ≡ y [MOD m] := by
  have hh' : 2*j*(x%m) ≡ 2*j*(y%m) [MOD m] :=
    (((Nat.mod_modEq x m).mul_left (2*j)).trans hh).trans ((Nat.mod_modEq y m).mul_left _).symm
  exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 2*j)
    ((Nat.mod_add_div _ m).symm.trans
      ((congrArg₂ (· + ·) hh' (congrArg (m*·) he)).trans (Nat.mod_add_div _ m)))

theorem count_fibers {α : Type} [DecidableEq α] {U : Finset ℕ} {t : Finset α} {A : ℝ}
    {f : ℕ → α} (hf : ∀ x ∈ U, f x ∈ t) (hn : 0 ≤ A)
    (hc : ∀ a, classCount S m a * d ≤ A) (hs : U ⊆ S)
    (he : ∀ x ∈ U, ∀ y ∈ U, f x = f y → x ≡ y [MOD m]) :
    (U.card:ℝ) * d ≤ t.card * A := by
  have ht : (U.card:ℝ) = ∑ a ∈ t, ((U.filter fun x => f x = a).card:ℝ) := by
    simpa using (sum_fiberwise_of_maps_to hf (fun _ => (1:ℝ))).symm
  rw [ht,sum_mul,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun a _ => ?_
  rcases (U.filter (fun x => f x = a)).eq_empty_or_nonempty with h|⟨z,hz⟩
  · simpa [h] using hn
  refine le_trans ?_ (hc z)
  apply mul_le_mul_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Nat.cast_le.mpr
  apply card_le_card
  intro x hx
  obtain ⟨hx,hfx⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hs hx,he x hx z (mem_filter.mp hz).1 (hfx.trans (mem_filter.mp hz).2.symm)⟩

theorem Sample.frequency (s : Sample X W r h J e T S) (i : Row) (hj : 0 < j)
    (hd : 0 < d) (hd' : (d:ℝ) ≤ level T) :
    ((S.filter (fun x => d ∣ remPart W i j x)).card:ℝ)*d ≤
      60000000*j*tau d^2*S.card := by
  let U := S.filter fun x => d ∣ remPart W i j x
  have hp := s.pos
  have hτ := zero_le_one.trans (tau_ge_one hd)
  change (U.card:ℝ)*d ≤ _
  rcases U.eq_empty_or_nonempty with ht|ht
  · rw [ht,card_empty,Nat.cast_zero,zero_mul]; positivity
  let y := U.min' ht
  have hy : y ∈ U := min'_mem _ _
  have hm := s.primes y (mem_filter.mp hy).1
  have hdX : d ≤ X := Nat.cast_le.mp (hd'.trans (by
    rw [← s.log,level,exp_le_exp]
    linarith [s.big]))
  have hcy : d.Coprime y := (hm.1.coprime_iff_not_dvd.mpr
    (fun hdv => hm.2.1.not_ge ((Nat.le_of_dvd hd hdv).trans hdX))).symm
  let f := fun x => (bucket W y d x,part (W*d) j x)
  have hf : ∀ x ∈ U, f x ∈ d.divisors ×ˢ range (2*j) := fun x _ =>
    mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _,hd.ne'⟩,
      mem_range.mpr (part_lt (Nat.mul_pos hp hd) hj x)⟩
  have hq (x : ℕ) (hx : x ∈ U) : y ≡ x [MOD W] :=
    hm.2.2.2.trans (s.primes _ (mem_filter.mp hx).1).2.2.2.symm
  refine le_trans (count_fibers hf (by positivity) (fun a => s.bound d a hd hd')
    (filter_subset _ _) ?_) ?_
  · intro x hx z hz he
    exact part_eq hj (same_bucket hd hp hcy (mem_filter.mp hy).2 (mem_filter.mp hx).2
      (mem_filter.mp hz).2 (hq _ hx) (hq _ hz) (min'_le U x hx) (min'_le U z hz)
      (congrArg Prod.fst he)) (congrArg Prod.snd he)
  · rw [card_product,card_range,tau]
    push_cast
    exact le_of_eq (by ring)

end
end Multiplicity.Primes
