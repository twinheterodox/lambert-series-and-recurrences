module
public import NormalLambert.Observe

@[expose] public section
namespace NormalLambert
open LargeBases Finset Filter
noncomputable section
open scoped Classical
variable {s : Bool → ℕ} {x J H b M W a d : ℕ} {f g : ℕ → ℕ}

/-- For an index minimal among unresolved disagreements, the other
terms of the divisor sums cancel. -/
lemma isolate (hd : 0 < d) (ha : 0 < a) (hlt : a < d) (had : a ∣ d)
    (he : ∀ n, n ∣ d → n ∣ cap H → n ∣ a)
    (h : ∀ n, 0 < n → n < d → ¬ n ∣ cap H → f n = g n) :
    (F f d : ℝ) - F f a - ((F g d : ℝ) - F g a) = (f d:ℝ) - g d := by
  let U := d.divisors \ a.divisors
  have hmem : d ∈ U := mem_sdiff.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_refl _,hd.ne'⟩,
    fun t => hlt.not_ge (Nat.le_of_dvd ha (Nat.dvd_of_mem_divisors t))⟩
  have hh : ∑ n ∈ U.erase d, f n = ∑ n ∈ U.erase d, g n := by
    apply sum_congr rfl
    intro n hn
    obtain ⟨hne,hn'⟩ := mem_erase.mp hn
    obtain ⟨hnd,hna⟩ := mem_sdiff.mp hn'
    have hdiv := Nat.dvd_of_mem_divisors hnd
    exact h _ (Nat.pos_of_mem_divisors hnd) (lt_of_le_of_ne (Nat.le_of_dvd hd hdiv) hne)
      (fun t => hna (Nat.mem_divisors.mpr ⟨he n hdiv t,ha.ne'⟩))
  have eq (u : ℕ → ℕ) : F u d = (∑ n ∈ U.erase d, u n) + u d + F u a := by
    rw [sum_erase_add _ _ hmem]
    exact (F_sub had hd).symm
  rw [eq f,eq g,hh]
  push_cast
  ring

lemma rounding (hf : Bound f b M) (hg : Bound g b M) (he : value f b = value g b)
    (hw : Fits b M J H) (y z : ℕ)
    (hiso : (F f d : ℝ) - F f a - ((F g d : ℝ) - F g a) = (f d:ℝ) - g d)
    (hp : |tail f b y - tail f b z - ((F f d : ℝ) - F f a)/(b:ℝ)^J| ≤ err b (budget*M) H)
    (hn : |tail g b y - tail g b z - ((F g d : ℝ) - F g a)/(b:ℝ)^J| ≤ err b (budget*M) H) :
    f d = g d := by
  obtain ⟨u,hu⟩ := hf.integral hg he y
  obtain ⟨v,hv⟩ := hf.integral hg he z
  let k : ℤ := (u-v)*(b:ℤ)^J - ((f d:ℤ) - g d)
  have bp : 0 < (b : ℝ)^J := by have := hf.base; positivity
  have aux : |(k:ℝ)| < 1 := by
    have h := (abs_sub _ _).trans (add_le_add hp hn)
    have hh := mul_le_mul_of_nonneg_right h bp.le
    rw [← abs_of_pos bp,← abs_mul] at hh
    rw [abs_of_pos bp] at hh
    have eq : (k:ℝ) = (tail f b y - tail f b z - ((F f d : ℝ) - F f a)/(b:ℝ)^J -
        (tail g b y - tail g b z - ((F g d : ℝ) - F g a)/(b:ℝ)^J)) * (b:ℝ)^J := by
      unfold k
      push_cast
      rw [hu,hv,← hiso]
      field_simp
      ring
    rw [eq]
    exact hh.trans_lt (by linarith only [hw.2.2.2])
  have hk : |k| < (1:ℤ) := by exact_mod_cast aux
  have h0 : k = 0 := by rw [abs_lt] at hk; omega
  unfold k at h0
  have hm : (M:ℤ) < (b:ℤ)^J := by exact_mod_cast hw.2.2.1
  have h1 := hf.bound d
  have h2 := hg.bound d
  rcases lt_trichotomy (u-v) 0 with lt|eq|gt
  · have l := mul_le_mul_of_nonneg_right (show u-v ≤ -1 by omega)
      (show (0:ℤ) ≤ (b:ℤ)^J by positivity)
    rw [neg_one_mul] at l
    omega
  · rw [eq,zero_mul] at h0
    omega
  · have l := le_mul_of_one_le_left (show (0:ℤ) ≤ (b:ℤ)^J by positivity)
      (show (1:ℤ) ≤ u-v by omega)
    omega

/-- A uniformly bounded number of arbitrarily far observations rules
out the first disagreement outside a fixed finite divisor set. -/
theorem remote (hw : Fits b M J H) (hd : 0 < d) (hne : ¬ d ∣ cap H) :
    ∃ B : ℕ, ∀ N : ℕ, ∃ L : Finset ℕ, L.card ≤ B ∧ (∀ n ∈ L, N < n) ∧
      ∀ f g : ℕ → ℕ, Bound f b M → Bound g b M → value f b = value g b →
        (∀ n ∈ L, f n = 0) → (∀ n ∈ L, g n = 0) →
        (∀ n, 0 < n → n < d → ¬ n ∣ cap H → f n = g n) → f d = g d := by
  obtain ⟨a,p,ha,hp,rfl,ht,hsmall⟩ := large_factor hd hne
  obtain ⟨s,W,r⟩ := reading ha hp ht hw.2.1
  obtain ⟨B,hB⟩ := observe r.grid (hw.1.trans_le hw.2.1)
  refine ⟨B,fun N => ?_⟩
  obtain ⟨L,x,hl,hn,hgood,h⟩ := hB N
  refine ⟨L,hl,hn,fun f g hf hg he hz hz' ih => ?_⟩
  have hlt := lt_mul_of_one_lt_right ha hp.one_lt
  exact rounding hf hg he hw _ _ (isolate hd ha hlt (dvd_mul_right _ _) hsmall ih)
    (r.error hf hw.1 hw.2.1 hgood (h f hz)) (r.error hg hw.1 hw.2.1 hgood (h g hz'))

end
end NormalLambert
