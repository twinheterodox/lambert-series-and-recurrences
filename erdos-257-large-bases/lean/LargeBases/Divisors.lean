module

public import LargeBases.Series

@[expose] public section
namespace LargeBases
open E257 E257.Sieve Finset
noncomputable section
open scoped Classical

structure Cof (z : ℝ) (t u : ℕ) : Prop where
  pos : 0 < u
  rough : rough z u
  len : Ω u ≤ t

variable {f : ℕ → ℕ} {b M a a₀ m n u v w t r k c s : ℕ} {z y : ℝ}

theorem Cof.weaken (hu : Cof z t u) (hy : y ≤ z) (hr : t ≤ r) : Cof y r u :=
  ⟨hu.pos,fun p hp hd => hy.trans_lt (hu.rough p hp hd),hu.len.trans hr⟩

theorem Cof.of_dvd (hu : Cof z t u) (hw : w ∣ u) : Cof z t w :=
  ⟨Nat.pos_of_dvd_of_pos hw hu.pos,fun p hp hd => hu.rough p hp (hd.trans hw),
    (Ω_mono hw hu.pos).trans hu.len⟩

theorem Cof.mul (hu : Cof z t u) (hv : Cof z r v) : Cof z (t+r) (u*v) := by
  refine ⟨Nat.mul_pos hu.pos hv.pos,fun p hp hd => ?_,?_⟩
  · exact (hp.dvd_mul.mp hd).elim (hu.rough _ hp) (hv.rough _ hp)
  · rw [Ω_mul hu.pos hv.pos]
    exact Nat.add_le_add hu.len hv.len

theorem Cof.one : Cof z t 1 :=
  ⟨by decide,fun _ hp hd => (hp.not_dvd_one hd).elim,by simp⟩

theorem Cof.large (hu : Cof z t u) (hne : 1 < u) : z < u := by
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hne.ne'
  exact (hu.rough p hp hd).trans_le (Nat.cast_le.mpr (Nat.le_of_dvd hu.pos hd))

theorem Cof.card (hu : Cof z t u) : u.divisors.card ≤ 2^t := by
  have h : (u.divisors.card:ℝ) ≤ (2:ℝ)^t :=
    (tau_pow hu.pos).trans (pow_le_pow_right₀ (by norm_num) hu.len)
  exact_mod_cast h

def Occurs (f : ℕ → ℕ) (a t m : ℕ) : Prop :=
  ∀ z : ℝ, ∃ u, Cof z t u ∧ 1 < u ∧ m ≤ f (a*u)

def Least (f : ℕ → ℕ) (a₀ : ℕ) : Prop :=
  0 < a₀ ∧ (∃ t, Occurs f a₀ t 1) ∧
  ∀ c, 0 < c → ∀ t, Occurs f c t 1 → a₀ ≤ c

def Exclude (f : ℕ → ℕ) (a₀ t : ℕ) (z : ℝ) : Prop :=
  ∀ c, 0 < c → ∀ w, Cof z t w → 1 < w → 0 < f (c*w) → a₀ ≤ c

theorem choose_least (he : ∃ a, 0 < a ∧ ∃ t, Occurs f a t 1) : ∃ a₀, Least f a₀ := by
  obtain ⟨hp,ht⟩ := Nat.find_spec he
  exact ⟨Nat.find he,hp,ht,fun c hc t ho => Nat.find_min' he ⟨hc,t,ho⟩⟩

theorem uniform_cut {A : Finset ℕ} {P : ℕ → ℕ → Prop}
    (he : ∀ c ∈ A, ∃ z, ∀ w, Cof z t w → P c w) :
    ∃ z, ∀ c ∈ A, ∀ w, Cof z t w → P c w := by
  induction A using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | @insert c A hc ih =>
    obtain ⟨y,hy⟩ := he c (mem_insert_self _ _)
    obtain ⟨z,hz⟩ := ih (fun i hi => he i (mem_insert_of_mem hi))
    refine ⟨max y z,fun i hi w hw => ?_⟩
    rcases mem_insert.mp hi with rfl|hi
    · exact hy _ (hw.weaken (le_max_left _ _) le_rfl)
    · exact hz i hi _ (hw.weaken (le_max_right _ _) le_rfl)

theorem occurrence (A : ℕ)
    (h : ∀ z, ∃ c, c ∈ Icc 1 A ∧ ∃ w, Cof z t w ∧ 1 < w ∧ m ≤ f (c*w)) :
    ∃ c, c ∈ Icc 1 A ∧ Occurs f c t m := by
  by_contra! hn
  have he (c) (hc : c ∈ Icc 1 A) : ∃ z, ∀ w, Cof z t w → 1 < w → ¬ m ≤ f (c*w) := by
    have hh := hn c hc
    unfold Occurs at hh
    push Not at hh
    exact hh.imp (fun _ h' w hw h1 => not_le.mpr (h' w hw h1))
  obtain ⟨z,hz⟩ := uniform_cut he
  obtain ⟨c,hc,w,hw,h1,hf⟩ := h z
  exact hz c hc w hw h1 hf

theorem Least.exclude (hl : Least f a₀) (t : ℕ) : ∃ z, Exclude f a₀ t z := by
  have he (c) (hc : c ∈ range a₀) : ∃ z, ∀ w, Cof z t w →
      0 < c → 1 < w → f (c*w) = 0 := by
    by_contra! hn
    by_cases h : 0 < c
    · apply (mem_range.mp hc).not_ge
      apply hl.2.2 c h t
      intro z
      obtain ⟨w,hw,_,h1,hf⟩ := hn z
      exact ⟨w,hw,h1,Nat.pos_of_ne_zero hf⟩
    · obtain ⟨_,_,hh,_⟩ := hn 0
      exact h hh
  obtain ⟨z,hz⟩ := uniform_cut he
  exact ⟨z,fun c hc w hw h1 hf => le_of_not_gt fun hlt =>
    hf.ne' (hz c (mem_range.mpr hlt) w hw hc h1)⟩

def fresh (f : ℕ → ℕ) (m u : ℕ) := F f (m*u) - F f m

theorem F_sub (hd : m ∣ n) (hn : 0 < n) :
    (∑ d ∈ n.divisors \ m.divisors, f d) + F f m = F f n :=
  sum_sdiff (Nat.divisors_subset_of_dvd hn.ne' hd)

theorem fresh_eq (hm : 0 < m) (hu : 0 < u) :
    fresh f m u = ∑ d ∈ (m*u).divisors \ m.divisors, f d := by
  unfold fresh
  rw [← F_sub (dvd_mul_right m u) (Nat.mul_pos hm hu),Nat.add_sub_cancel]

theorem deposit (hm : 0 < m) (hu : 0 < u) : fresh f m u + F f m = F f (m*u) := by
  rw [fresh_eq hm hu]
  exact F_sub (dvd_mul_right _ _) (Nat.mul_pos hm hu)

theorem fresh_mono (hm : 0 < m) (hu : 0 < u) (hv : 0 < v) :
    fresh f m u ≤ fresh f m (u*v) := by
  unfold fresh
  rw [← Nat.mul_assoc,← F_sub (dvd_mul_right (m*u) v) (by positivity)]
  omega

theorem fresh_add (hm : 0 < m) (hu : 0 < u) (hv : u < v) :
    fresh f m u + f (m*v) ≤ fresh f m (u*v) := by
  have hv0 := hu.trans hv
  have h : m*v ∈ ((m*u)*v).divisors \ (m*u).divisors := by
    apply mem_sdiff.mpr
    refine ⟨Nat.mem_divisors.mpr ⟨?_,by positivity⟩,fun h => ?_⟩
    · rw [Nat.mul_right_comm]
      exact dvd_mul_right _ _
    · exact (Nat.mul_lt_mul_of_pos_left hv hm).not_ge
        (Nat.le_of_dvd (by positivity) (Nat.mem_divisors.mp h).1)
  have hl : f (m*v) ≤ ∑ d ∈ ((m*u)*v).divisors \ (m*u).divisors, f d :=
    single_le_sum (fun _ _ => Nat.zero_le _) h
  have ha := deposit (f:=f) hm hu
  have hb := deposit (f:=f) hm (show 0 < u*v by positivity)
  rw [← Nat.mul_assoc,← F_sub (dvd_mul_right (m*u) v) (by positivity)] at hb
  omega

theorem Occurs.pack (ho : Occurs f a t m) (ha : 0 < a) (s : ℕ) (z : ℝ) :
    ∃ v, Cof z (s*t) v ∧ s*m ≤ fresh f a v := by
  induction s with
  | zero => exact ⟨1,Cof.one,by simp⟩
  | succ s ih =>
    obtain ⟨v,hv,hf⟩ := ih
    obtain ⟨u,hu,h1,hfu⟩ := ho (max z v)
    have hvu : v < u := by
      exact_mod_cast (le_max_right _ _).trans_lt (hu.large h1)
    rw [Nat.succ_mul,Nat.succ_mul]
    exact ⟨v*u,hv.mul (hu.weaken (le_max_left _ _) le_rfl),
      (Nat.add_le_add hf hfu).trans (fresh_add ha hv.pos hvu)⟩

theorem divisor_count (hm : 0 < m) (ha : 0 < a₀) :
    (m.divisors.filter (a₀ ≤ ·)).card ≤ m / a₀ := by
  have h : (m.divisors.filter (a₀ ≤ ·)).card ≤ (Icc 1 (m / a₀)).card := by
    apply card_le_card_of_injOn (fun c => m / c)
    · intro c hc
      obtain ⟨hd,hl⟩ := mem_filter.mp hc
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hm (Nat.mem_divisors.mp hd).1)
        (Nat.pos_of_mem_divisors hd),Nat.div_le_div_left hl ha⟩
    · intro c hc d hd he
      have ec := Nat.div_div_self (Nat.mem_divisors.mp (mem_filter.mp hc).1).1 hm.ne'
      have ed := Nat.div_div_self (Nat.mem_divisors.mp (mem_filter.mp hd).1).1 hm.ne'
      exact ec.symm.trans ((congrArg (fun i => m / i) he).trans ed)
  simpa using h

theorem factors {d : ℕ} (h : d ∈ (m*u).divisors \ m.divisors) :
    ∃ c ∈ m.divisors, ∃ w ∈ u.divisors, 1 < w ∧ c*w = d := by
  obtain ⟨hi,hn⟩ := mem_sdiff.mp h
  obtain ⟨hd,hp⟩ := Nat.mem_divisors.mp hi
  obtain ⟨c,w,hc,hw,rfl⟩ := Nat.dvd_mul.mp hd
  have hmw := left_ne_zero_of_mul hp
  have huw := right_ne_zero_of_mul hp
  refine ⟨c,Nat.mem_divisors.mpr ⟨hc,hmw⟩,w,Nat.mem_divisors.mpr ⟨hw,huw⟩,?_,rfl⟩
  have hpw := Nat.pos_of_dvd_of_pos hw (Nat.pos_of_ne_zero huw)
  by_contra! hl
  rw [show w = 1 by omega,mul_one] at hn
  exact hn (Nat.mem_divisors.mpr ⟨hc,hmw⟩)

theorem fresh_pos (hm : 0 < m) (hu : 0 < u) (h : 0 < fresh f m u) :
    ∃ c ∈ m.divisors, ∃ w ∈ u.divisors, 1 < w ∧ 0 < f (c*w) := by
  rw [fresh_eq hm hu] at h
  by_contra! hn
  apply h.ne'
  apply sum_eq_zero
  intro d hd
  obtain ⟨c,hc,w,hw,h1,rfl⟩ := factors hd
  exact Nat.eq_zero_of_le_zero (hn c hc w hw h1)

theorem fresh_bound (hm : 0 < m) (ha : 0 < a₀) (hx : Exclude f a₀ t z)
    (hu : Cof z t u)
    (hf : ∀ c, 0 < c → c ≤ m → ∀ w, Cof z t w → 1 < w → f (c*w) ≤ M) :
    fresh f m u ≤ m / a₀ * u.divisors.card * M := by
  let S := ((m*u).divisors \ m.divisors).filter (fun d => 0 < f d)
  let C := m.divisors.filter (a₀ ≤ ·)
  have hs : S ⊆ (C ×ˢ u.divisors).image (fun p => p.1*p.2) := by
    intro d hd
    obtain ⟨hd,hp⟩ := mem_filter.mp hd
    obtain ⟨c,hc,w,hw,h1,rfl⟩ := factors hd
    have hl := hx _ (Nat.pos_of_mem_divisors hc) _ (hu.of_dvd (Nat.mem_divisors.mp hw).1) h1 hp
    exact mem_image.mpr ⟨(c,w),mem_product.mpr ⟨mem_filter.mpr ⟨hc,hl⟩,hw⟩,rfl⟩
  have hc := (card_le_card hs).trans card_image_le
  rw [card_product] at hc
  have he : fresh f m u = ∑ d ∈ S, f d := by
    rw [fresh_eq hm hu.pos]
    symm
    exact sum_subset (filter_subset _ _) fun d hd hn => by
      by_contra h
      exact hn (mem_filter.mpr ⟨hd,Nat.pos_of_ne_zero h⟩)
  rw [he]
  calc
    _ ≤ ∑ _d ∈ S, M := by
      apply sum_le_sum
      intro d hd
      obtain ⟨c,hc,w,hw,h1,rfl⟩ := factors (mem_filter.mp hd).1
      exact hf _ (Nat.pos_of_mem_divisors hc) (Nat.le_of_dvd hm (Nat.mem_divisors.mp hc).1) _
        (hu.of_dvd (Nat.mem_divisors.mp hw).1) h1
    _ = S.card * M := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (hc.trans (Nat.mul_le_mul_right _ (divisor_count hm ha)))

theorem fresh_small (hm : 0 < m) (hs : m < a₀) (hx : Exclude f a₀ t z)
    (hu : Cof z t u) : fresh f m u = 0 := by
  by_contra hn
  obtain ⟨c,hc,w,hw,h1,hf⟩ := fresh_pos hm hu.pos (Nat.pos_of_ne_zero hn)
  exact hs.not_ge ((hx _ (Nat.pos_of_mem_divisors hc) _ (hu.of_dvd (Nat.mem_divisors.mp hw).1)
    h1 hf).trans (Nat.le_of_dvd hm (Nat.mem_divisors.mp hc).1))

theorem F_le (hf : ∀ d, f d ≤ M) (n : ℕ) : F f n ≤ n.divisors.card * M := by
  simpa [F] using sum_le_card_nsmul n.divisors f M (fun d _ => hf d)

theorem fresh_cost (hm : 0 < m) (ha : 0 < a₀) (hx : Exclude f a₀ t z)
    (hu : Cof z t u) (hf : ∀ d, f d ≤ M) :
    (fresh f m u:ℝ) ≤ (m:ℝ) / a₀ * tau u * M := by
  have h := fresh_bound hm ha hx hu (M:=M) (fun _ _ _ _ _ _ => hf _)
  have hd : ((m / a₀ : ℕ):ℝ) ≤ (m:ℝ) / a₀ := by
    apply (le_div_iff₀ (by positivity)).mpr
    exact_mod_cast Nat.div_mul_le_self m a₀
  exact (Nat.cast_le.mpr h).trans (by push_cast; unfold tau; gcongr)

theorem Exclude.weaken (hx : Exclude f a₀ t z) (hy : z ≤ y) (hr : r ≤ t) :
    Exclude f a₀ r y :=
  fun c hc w hw => hx c hc w (hw.weaken hy hr)

theorem Data.mpos (h : Data f b M) : 0 < M := by
  obtain ⟨d,hd,_⟩ := h.inf.exists_gt 0
  exact (Nat.pos_of_ne_zero hd).trans_le (h.bound _)
end
end LargeBases
