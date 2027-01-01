module
public import Multiplicity.Obstruction

@[expose] public section
namespace Multiplicity
open Finset LargeBases Filter
open scoped Topology
noncomputable section
variable {b y n : ℕ} {f : ℕ → ℕ} {K x : ℝ}

theorem finish (hb : 2 ≤ b) (hf : ∀ i, f i < b) (h0 : f 0 = 0)
    (hr : ∀ n ≥ y, 0 < x - pref b f n ∧ x - pref b f n ≤ 1/(b:ℝ)^n) :
    Represents b x f := by
  have bp := one_lt hb
  have ht : Tendsto (fun n => x - pref b f n) atTop (𝓝 0) := by
    have hg := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ 1/(b:ℝ))
      ((div_lt_one (by positivity)).mpr bp)
    simp only [div_pow,one_pow] at hg
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hg
      ((eventually_ge_atTop y).mono fun n hn => (hr n hn).1.le)
      ((eventually_ge_atTop y).mono fun n hn => (hr n hn).2)
  have he : value f b = x := by
    have hs := (series hb hf).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
    exact (sub_eq_zero.mp (tendsto_nhds_unique (tendsto_const_nhds.sub hs) ht)).symm
  refine ⟨h0,hf,Set.infinite_of_forall_exists_gt fun i => ?_,he⟩
  by_contra! h
  let n := max y i
  have hn : ∀ j : ℕ, f (n+(j+1)) = 0 := by
    intro j
    by_contra h'
    have := h (n+(j+1)) h'
    unfold n at this
    omega
  have ha := after hb hf n
  have ht' := (hr n (le_max_left _ _)).1
  rw [he,← sub_zero (pref b f n)] at ha
  simpa [hn,ne_of_gt ht'] using ha.tsum_eq.symm

def takeDigit (b n : ℕ) (r : ℝ) := ⌈r / w b n⌉₊ - 1

theorem take_spec (hb : 2 ≤ b)
    (hr : 0 < x) (hx : x ≤ 1/(b:ℝ)^n) :
    takeDigit b (n+1) x < b ∧ 0 < x - takeDigit b (n+1) x * w b (n+1) ∧
    x - takeDigit b (n+1) x * w b (n+1) ≤ w b (n+1) := by
  have hw := w_pos hb (Nat.succ_pos n)
  have hd := div_pos hr hw
  have hp := Nat.ceil_pos.mpr hd
  have hl : ⌈x / w b (n+1)⌉₊ ≤ b := by
    apply Nat.ceil_le.mpr
    apply (div_le_iff₀ hw).mpr
    have h := mul_le_mul_of_nonneg_left (w_gt hb (Nat.succ_pos n)).le
      (Nat.cast_nonneg (α:=ℝ) b)
    rw [pow_succ] at h
    exact hx.trans (le_trans (by field_simp; exact le_rfl) h)
  have eq : (⌈x / w b (n+1)⌉₊:ℝ) = takeDigit b (n+1) x + (1:ℝ) := by
    exact_mod_cast (show ⌈x / w b (n+1)⌉₊ = takeDigit b (n+1) x + 1 by exact (Nat.sub_add_cancel hp).symm)
  have h₁ := Nat.ceil_lt_add_one hd.le
  have h₂ := Nat.le_ceil (x / w b (n+1))
  rw [eq] at h₁ h₂
  have h₃ := (lt_div_iff₀ hw).mp (lt_of_add_lt_add_right h₁)
  have h₄ := (div_le_iff₀ hw).mp h₂
  exact ⟨by unfold takeDigit; omega,by linarith,by linarith⟩

theorem extend (hb : 2 ≤ b) (hk : 2*K < b) (supply : Supply K)
    (hy : 1 ≤ y) (hi : ∃ a : ℤ, (a:ℝ) = (b:ℝ)^y*x)
    (hf : ∀ i, f i < b) (h0 : f 0 = 0) (h1 : f 1 = 0)
    (hr : 0 < x - pref b f y ∧ x - pref b f y ≤ 1/(b:ℝ)^y) :
    ∃ g, Represents b x g ∧ ∀ i ≤ y, g i = f i := by
  let r : ℕ → ℝ := Nat.rec (x - pref b f y) (fun j t =>
    t - takeDigit b (y+j+1) t * w b (y+j+1))
  let g : ℕ → ℕ := fun i => if i ≤ y then f i else takeDigit b i (r (i-(y+1)))
  have hinit (i : ℕ) (hi : i ≤ y) : g i = f i := ite_eq_left hi
  have he (j : ℕ) : g (y+j+1) = takeDigit b (y+j+1) (r j) := by
    simp [g,show ¬y+j+1 ≤ y by omega,show y+j+1-(y+1)=j by omega]
  have hp (j : ℕ) : x - pref b g (y+j) = r j := by
    induction j with
    | zero => exact congrArg (x - ·) (pref_congr hinit)
    | succ j ih =>
      rw [← Nat.add_assoc,pref_step,he,← sub_sub,ih]
  have H : ∀ j, (∀ i ≤ y+j, g i < b) ∧ 0 < r j ∧ r j ≤ 1/(b:ℝ)^(y+j) := by
    intro j
    induction j with
    | zero => exact ⟨fun i hi => by rw [hinit i hi]; exact hf i, hr⟩
    | succ j ih =>
      rw [← Nat.add_assoc]
      have hs := take_spec hb ih.2.1 ih.2.2
      have hB : ∀ i ≤ y+j+1, g i < b := by
        intro i hi
        rcases Nat.eq_or_lt_of_le hi with e | e
        · rw [e,he]; exact hs.1
        exact ih.1 i (by omega)
      refine ⟨hB,hs.2.1,?_⟩
      let t : ℕ → ℕ := fun i => if i ≤ y+j+1 then g i else 0
      have ht : ∀ i, t i < b := by
        intro i
        dsimp [t]
        split
        next h => exact hB i h
        next => omega
      have heq : x - pref b t (y+j+1) = r (j+1) := by
        rw [pref_congr (g:=g) (fun i hi => ite_eq_left hi)]
        exact hp (j+1)
      have hi' : ∃ a : ℤ, (a:ℝ) = (b:ℝ)^(y+j+1)*x := by
        obtain ⟨a,ha⟩ := hi
        refine ⟨a*b^(j+1),?_⟩
        push_cast
        rw [ha,add_assoc,pow_add]
        ring
      rw [← heq]
      exact obstruction hb ht (by simp [t,show 1 ≤ y+j+1 by omega,hinit 1 hy,h1])
        (fun i hi => ite_eq_right (not_le.mpr hi)) (by omega) hk supply hi' (heq.trans_le hs.2.2)
  refine ⟨g,finish (y:=y) hb (fun i => (H i).1 i (by omega)) ((hinit 0 (by omega)).trans h0) ?_,hinit⟩
  intro n hn
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [hp]
  exact (H j).2

end
end Multiplicity
