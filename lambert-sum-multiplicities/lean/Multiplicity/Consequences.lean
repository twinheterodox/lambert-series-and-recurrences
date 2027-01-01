module
public import Multiplicity.Window

@[expose] public section
namespace Multiplicity
open Finset LargeBases Filter
noncomputable section

def CoarseGrid (b m : ℕ) : Prop := ∀ a : ℕ, 1 ≤ a → a ≤ b^(m+1) →
  ∃! f, Represents b (a/(b:ℝ)^(2*m+1)) f

def FineGrid (b m : ℕ) : Prop := ∀ a : ℕ, 1 ≤ a → a ≤ b^(m+2) →
  ((∃! f, Represents b (a/(b:ℝ)^(2*m+2)) f) ↔
    ¬ ∃ k : ℕ, 1 ≤ k ∧ k < b ∧ a = k*(b^(m+1)+1))

def Affordable (b M : ℕ) : Prop :=
  ∃ f : ℕ → ℕ, f 0 = 0 ∧ (∀ i, f i ≤ M) ∧ (Function.support f).Infinite ∧
    ¬ Irrational (value f b)

def Formula (b m N : ℕ) (u : ℕ → ℤ) : Prop :=
  ∀ f, Represents b (1/(b:ℝ)^m) f → ∀ n > m, n ≤ m+N → (f n:ℤ) = b * u n - V m u n

variable {b m : ℕ} {K : ℝ}

theorem grids (hb : 4 ≤ b) (hk : 2*K < b) (supply : Supply K) (hm : 1 ≤ m) :
    CoarseGrid b m ∧ FineGrid b m := by
  constructor
  · intro a ha ha'
    rw [show 2*m+1 = 2*(m+1)-1 by omega]
    exact coarse hb (by omega) ha ha' hk supply
  intro a ha ha'
  rw [show 2*m+2 = 2*(m+1) by omega]
  constructor
  · rintro ⟨f,hf,_⟩ ⟨k,hk₀,hk₁,rfl⟩
    have he := hf.2.2.2
    push_cast at he
    exact missing hb (show 2 ≤ m+1 by omega) hk₀ hk₁ hf.2.1 he
  · intro hn
    apply fine_exists hb (by omega) ha' hk supply
    rintro ⟨k,hk'⟩
    apply hn
    refine ⟨k,?_,?_,hk'.trans (mul_comm _ _)⟩
    · by_contra! h
      rw [show k = 0 by omega,mul_zero] at hk'
      omega
    · by_contra! h
      rw [pow_succ b (m+1)] at ha'
      nlinarith [Nat.mul_le_mul_left (b^(m+1)+1) h]

theorem endpoint (hb : 4 ≤ b) (hk : 2*K < b) (supply : Supply K) (hm : 1 ≤ m) :
    ∃ f, Endpoint b m f := by
  obtain ⟨f,hf,_⟩ := (grids hb hk supply hm).1 (b^(m+1)) (Nat.succ_le_of_lt (by positivity)) le_rfl
  rw [Nat.cast_pow,show 2*m+1 = m+1+m by omega,pow_add _ (m+1),
    show (b:ℝ)^(m+1)/((b:ℝ)^(m+1)*(b:ℝ)^m) = 1/(b:ℝ)^m by field_simp] at hf
  exact ⟨f,by exact ⟨by omega,hm,hf⟩⟩

theorem upper (hb : 4 ≤ b) (hk : 2*K < b) (supply : Supply K) : Affordable b (b-1) := by
  obtain ⟨f,hf⟩ := endpoint hb hk supply (m:=1) le_rfl
  refine ⟨f,hf.rep.1,fun i => Nat.le_sub_one_of_lt (hf.rep.2.1 i),hf.rep.2.2.1,?_⟩
  rw [hf.rep.2.2.2]
  exact fun hi => hi ⟨1/(b:ℚ),by simp⟩

theorem words (supply : Supply K) (hm : 1 ≤ m) : ∃! u, Rule m u := by
  apply glue hm
  intro N
  obtain ⟨b,hb,hN,hk,A,hA,hA',hc⟩ :=
    ((eventually_ge_atTop 4).and ((eventually_ge_atTop (N+m)).and
      (((tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop (2*K))).and
      (uniform_tau 1)))).exists
  obtain ⟨f,hf⟩ := endpoint hb hk supply hm
  have hw := window hf hA hA' (show Control (b^1) A from hc)
  rw [pow_one] at hw
  exact ⟨_,hw.1,hw.2.1,fun n hn hn' => hw.2.2 n hn (by omega)⟩

theorem uniform (supply : Supply K) (k : ℕ) :
    ∀ᶠ b : ℕ in atTop, ∀ m ≥ 1, ∃ u, Rule m u ∧ Formula b m (b^k) u := by
  filter_upwards [eventually_ge_atTop 4,uniform_tau k] with b hb hc
  intro m hm
  obtain ⟨u,hu,_⟩ := words supply hm
  obtain ⟨A,hA,hA',hc⟩ := hc
  refine ⟨u,hu,?_⟩
  intro f hf n hn hn'
  have he : Endpoint b m f := ⟨by omega,hm,hf⟩
  rcases le_or_gt m (b^k) with h | h
  · exact (window he hA hA' (show Control (b^k) A from hc)).compare he h hu hn hn'
  · obtain ⟨he₁,he₂⟩ := above hu hn (by omega)
    rw [he₁,he₂,mul_one]
    have := short he hn (by omega)
    omega

end
end Multiplicity
