module

public import CoprimeSums.Density

@[expose] public section
noncomputable section
namespace PrimeWords
open Finset


namespace Screen
open CoprimeSums.Sieve

abbrev Weight := ℕ → ℝ

def test (R M a : ℕ) (w : Weight) : ℝ :=
  ∑ t ∈ range R, if t ≡ a [MOD M] then w t else 0

def Free (S : Finset ℕ) (M : ℕ) := ∀ i ∈ S, M.Coprime i

def Model (S : Finset ℕ) (w : Weight) (r E : ℝ) :=
  ∀ R M a : ℕ, 0 < M → Free S M → |test R M a w - (R:ℝ)/M * r| ≤ E

variable {w v : Weight} {r s E F : ℝ} {S T : Finset ℕ} {B : ℕ → Finset ℕ}

theorem Model.mono (h : Model S w r E) (st : S ⊆ T) (ef : E ≤ F) : Model T w r F :=
  fun R M a hm hf => (h R M a hm fun i hi => hf i (st hi)).trans ef

theorem Model.one (S : Finset ℕ) : Model S 1 1 1 := by
  intro R M a hm _
  have h := empty_error id (fun _ => ∅) R M a hm
  simpa [C,sample,test,← sum_filter] using h

theorem Model.zero (S : Finset ℕ) (he : 0 ≤ E) : Model S 0 0 E := by
  intro R M a _ _
  simpa [test]

theorem Model.sub (h : Model S w r E) (g : Model S v s F) : Model S (w-v) (r-s) (E+F) := by
  intro R M a hM hf
  have ht : test R M a (w-v) = test R M a w - test R M a v := by
    simp only [test,Pi.sub_apply,← sum_filter,sum_sub_distrib]
  rw [ht,mul_sub,sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (h R M a hM hf) (g R M a hM hf))

theorem Model.add (h : Model S w r E) (g : Model S v s F) : Model S (w+v) (r+s) (E+F) := by
  intro R M a hM hf
  have ht : test R M a (w+v) = test R M a w + test R M a v := by
    simp only [test,Pi.add_apply,← sum_filter,sum_add_distrib]
  rw [ht,mul_add,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add (h R M a hM hf) (g R M a hM hf))

def bad (B : ℕ → Finset ℕ) (i : ℕ) : Weight := fun t => if t % i ∈ B i then 1 else 0

theorem bad_test {R M a i : ℕ} (h : M.Coprime i) (hb : ∀ j ∈ B i, j < i) :
    test R M a (bad B i*w) =
    ∑ j ∈ B i, test R (M*i) (Nat.chineseRemainder h a j).val w := by
  unfold test
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  have eq (j : ℕ) (hj : j ∈ B i) :
      t ≡ (Nat.chineseRemainder h a j).val [MOD M*i] ↔ t ≡ a [MOD M] ∧ t%i=j := by
    have e := (Nat.chineseRemainder h a j).property
    rw [← Nat.modEq_and_modEq_iff_modEq_mul h]
    simp only [Nat.ModEq, show (Nat.chineseRemainder h a j).val % M = a % M from e.1,
      show (Nat.chineseRemainder h a j).val % i = j%i from e.2, Nat.mod_eq_of_lt (hb j hj)]
  trans ∑ j ∈ B i, if t ≡ a [MOD M] ∧ t%i=j then w t else 0
  · by_cases ht : t ≡ a [MOD M] <;> simp [ht,bad]
  exact sum_congr rfl (fun j hj => if_congr (eq j hj).symm rfl rfl)

theorem Model.mask {i : ℕ} (h : Model S w r E) (hc : Free S i)
    (hb : ∀ j ∈ B i, j < i) (hi : 0 < i) :
    Model (insert i S) (bad B i*w) (p id B i * r) (#(B i)*E) := by
  intro R M a hM hf
  have H := hf i (mem_insert_self i S)
  have co : Free S (M*i) := fun j hj =>
    (hf j (mem_insert_of_mem hj)).mul_left (hc j hj)
  rw [bad_test H hb]
  have hs : (R:ℝ)/M * (p id B i * r) = ∑ _j ∈ B i, (R:ℝ)/(↑(M*i : ℕ):ℝ)*r := by
    rw [sum_const,nsmul_eq_mul,Nat.cast_mul,← div_div]
    simp only [p,id_eq]
    ring
  rw [hs,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun j _ => h R _ _ (Nat.mul_pos hM hi) co

end Screen

end PrimeWords
