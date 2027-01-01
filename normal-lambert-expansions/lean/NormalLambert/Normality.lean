module
public import NormalLambert.Frequency
public import NormalLambert.Positive

@[expose] public section
namespace NormalLambert
open Finset Filter MeasureTheory LargeBases
open scoped Classical Topology
noncomputable section

variable {b k s : ℕ} {x z : ℝ} {a c u : Row}

lemma joined_block (hb : 2 ≤ b) (ha : Digits b a) (c u : Row) (n : ℕ) :
    Block (joinRow b a c) s u n ↔
      Matches s 0 (fun j => u j % b) a n ∧ Matches s 0 (fun j => u j / b) c n := by
  have hp : 0 < b := by omega
  constructor
  · intro h
    constructor
    · intro j hj _
      dsimp only
      rw [← h j hj,joinRow,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (ha.2 _)]
    intro j hj _
    dsimp only
    rw [← h j hj,joinRow,Nat.add_mul_div_left _ _ hp,Nat.div_eq_of_lt (ha.2 _),zero_add]
  rintro ⟨h₁,h₂⟩ j hj
  rw [joinRow,h₁ j hj (by omega),h₂ j hj (by omega),Nat.mod_add_div]

lemma word_limit (hb : 2 ≤ b) (hk : 2 ≤ k) (x : ℝ) (s : ℕ) (u : Row) :
    ∀ᵐ z ∂critical b k, ∀ d c, AtCode b k x z d c → (∀ j < s, u j < b*k) →
      Tendsto (fun N : ℕ => (((range N).filter (Block (joinRow b d c) s u)).card:ℝ) / N)
        atTop (𝓝 ((1/((b*k:ℕ):ℝ))^s)) := by
  by_cases hu : ∀ j < s, u j < b*k
  · let v := fun j => u j % b
    let w := fun j => u j / b
    have hv : ∀ j < s, v j < b := fun _ _ => Nat.mod_lt _ (by omega)
    have hw : ∀ j < s, w j < k := fun j hj => (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr
      (by rw [mul_comm];exact hu j hj)
    have h := joint_frequency hb hk s v w hv hw x 0 (by omega)
    filter_upwards [h] with z hz d c ht _
    have hf := hz d c ht
    rw [Nat.sub_zero,← mul_pow,div_mul_div_comm,one_mul,← Nat.cast_mul] at hf
    refine hf.congr' (Eventually.of_forall fun N => ?_)
    have hx (n : ℕ) : suffix s 0 0 v w d c n =
        if Block (joinRow b d c) s u n then 1 else 0 := by
      simp only [suffix,v,w,joined_block hb ht.1]
    simp [hx]
  exact Eventually.of_forall fun _ _ _ _ h => (hu h).elim

def padded (s : ℕ) (w : Fin s → ℕ) : Row :=
  fun i => if h : i < s then w ⟨i,h⟩ else 0

lemma every_word (hb : 2 ≤ b) (hk : 2 ≤ k) (x : ℝ) :
    ∀ᵐ z ∂critical b k, ∀ d c, AtCode b k x z d c → Normal (b*k) (joinRow b d c) := by
  have hu := ae_all_iff.mpr fun s : ℕ =>
    ae_all_iff.mpr fun w : Fin s → ℕ => word_limit hb hk x s (padded s w)
  filter_upwards [hu] with z hz d c h s _ u hv
  let w : Fin s → ℕ := fun j => u j.val
  have he (j : ℕ) (hj : j < s) : padded s w j = u j := by simp [padded,hj,w]
  have heq : Block (joinRow b d c) s (padded s w) = Block (joinRow b d c) s u := by
    funext n
    apply propext
    exact forall_congr' fun j => forall_congr' fun hj => by rw [he j hj]
  have ht := hz s w d c h (fun j hj => by rw [he j hj];exact hv j hj)
  rw [heq] at ht
  exact ht

def exceptional (b q : ℕ) (x : ℝ) : Set ℝ :=
  {z | ∃ f, Digits q f ∧ value f b = x ∧ code q f = z ∧ ¬Normal q f}

/-- The exceptional set includes every code with even one nonnormal representative. -/
theorem normality (hb : 2 ≤ b) (hk : 2 ≤ k) (x : ℝ) :
    μH[exponent (b*k) k] (exceptional b (b*k) x) = 0 := by
  apply nonpos_iff_eq_zero.mp
  have h := ae_iff.mp (every_word hb hk x)
  rw [← h]
  apply measure_mono
  rintro z ⟨f,hf,hx,hz,hn⟩ h
  obtain ⟨a,c,ha,hc,rfl⟩ := decompose hb hf
  exact hn (h a c ⟨ha,hc,hx,hz⟩)

end
end NormalLambert
