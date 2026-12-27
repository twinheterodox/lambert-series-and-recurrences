module
public import Patterns.Maximum

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

namespace Signal
open E257 Sieve Pool Real
open scoped Classical
variable {A : Set ℕ} {a b n t D Z k P H L K : ℕ}

theorem unbounded (hb : 2 ≤ b) (hi : A.Infinite) (hq : ¬ Irrational (S A b)) :
    ∃ a, 0 < a ∧ Tendsto (height A a) atTop atTop := by
  obtain ⟨R,t₀,η,_,_,hη,hab⟩ := abundant hb hi hq
  have hf : ∃ᶠ M : ℝ in atTop, ∃ c ∈ (↑(Icc 1 R) : Set ℕ), ∃ E : Finset ℕ,
      M^(η/4) ≤ E.card ∧ ∀ e ∈ E, Piece A ∅ R t₀ η (log M) c e := by
    apply Eventually.frequently
    filter_upwards [hab,eventually_gt_atTop (0:ℝ)] with M hm hM
    obtain ⟨c,hc,E,he,h,_⟩ := hm ∅ (by rw [card_empty,Nat.cast_zero]; positivity)
    exact ⟨c,hc,E,he,h⟩
  obtain ⟨a,ha,h⟩ := (frequently_exists_finite (Icc 1 R).finite_toSet).mp hf
  have hp : 0 < a := (mem_Icc.mp ha).1
  refine ⟨a,hp,tendsto_atTop.2 fun n => ?_⟩
  filter_upwards [eventually_ge_atTop (n*t₀)] with t ht
  apply greatest
  intro Z
  have h₁ := (tendsto_rpow_atTop (by positivity : 0 < η/4)).eventually
    (eventually_ge_atTop (n:ℝ))
  have h₂ := (tendsto_exp_atTop.comp (tendsto_log_atTop.const_mul_atTop hη)).eventually
    (eventually_ge_atTop (Z:ℝ))
  obtain ⟨M,⟨E,hE,he⟩,h1,h2⟩ := (h.and_eventually (h₁.and h₂)).exists
  obtain ⟨F,hF,hc⟩ := exists_subset_card_eq (Nat.cast_le.mp (h1.trans hE))
  obtain ⟨D,⟨hd,hD,hr⟩,hn⟩ := combine (fun e h => he e (hF h)) hp (Z:=Z) h2
  rw [hc] at hD hn
  exact ⟨D,⟨hd,hD.trans ht,hr⟩,hn⟩

theorem slow (ht : Tendsto (height A a) atTop atTop) (n t₀ P : ℕ) :
    ∃ t ≥ t₀, n < height A a t ∧ height A a (t+P) ≤ 2^(P+1)*height A a t := by
  obtain ⟨r,hr⟩ := eventually_atTop.mp ((eventually_ge_atTop t₀).and
    (ht.eventually (eventually_gt_atTop n)))
  by_contra! hn
  have h (i : ℕ) : 2^(r+i*P)*2^i ≤ 2^r * height A a (r+i*P) := by
    induction i with
    | zero =>
      simp only [zero_mul,add_zero,pow_zero,mul_one]
      exact Nat.le_mul_of_pos_right _ (hr r le_rfl).2.bot_lt
    | succ i ih =>
      have hx := hr (r+i*P) (Nat.le_add_right _ _)
      have hh := hn _ hx.1 hx.2
      rw [add_mul,one_mul,← add_assoc,pow_add,pow_succ]
      calc
        _ = 2^(P+1) * (2^(r+i*P)*2^i) := by rw [pow_succ]; ring
        _ ≤ 2^(P+1) * (2^r * height A a (r+i*P)) := Nat.mul_le_mul_left _ ih
        _ ≤ _ := by rw [mul_left_comm]; exact Nat.mul_le_mul_left _ hh.le
  let i := 2^r*a
  have hh := (h i).trans (Nat.mul_le_mul_left _ (height_bound A a _))
  rw [← mul_assoc,mul_comm (2^r*a) (2^(r+i*P))] at hh
  exact (Nat.lt_two_pow_self (n:=i)).not_ge (Nat.le_of_mul_le_mul_left hh (by positivity))

end Signal

end Patterns
