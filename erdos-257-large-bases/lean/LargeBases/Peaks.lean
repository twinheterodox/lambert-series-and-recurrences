module

public import LargeBases.Divisors

@[expose] public section
namespace LargeBases
open E257 E257.Sieve Finset
noncomputable section
open scoped Classical

variable {f : ℕ → ℕ} {b M a₀ R B A t a m s : ℕ}

/-- Bounds for the signed change at the marked position. -/
def Change (f : ℕ → ℕ) (a R L U : ℕ) : Prop :=
  ∀ z : ℝ, ∃ v, 1 < v ∧ rough z v ∧ ∃ y : ℝ, ∀ u u', Cof y R u → Cof y R u' →
    L + F f (a*u') ≤ F f (a*v*u) ∧ F f (a*v*u) ≤ U + F f (a*u')

theorem change_of_fresh {L U : ℕ} (ha : 0 < a)
    (h : ∀ z : ℝ, ∃ v, 1 < v ∧ rough z v ∧ ∃ y : ℝ, ∀ u u', Cof y R u → Cof y R u' →
      L + fresh f a u' ≤ fresh f a (v*u) ∧ fresh f a (v*u) ≤ U) :
    Change f a R L U := by
  intro z
  obtain ⟨v,hv,hr,y,hy⟩ := h z
  refine ⟨v,hv,hr,y,fun u u' hu hu' => ?_⟩
  obtain ⟨hl,hh⟩ := hy u u' hu hu'
  rw [Nat.mul_assoc,← deposit ha (Nat.mul_pos (by omega : 0 < v) hu.pos),← deposit ha hu'.pos]
  omega

theorem peak (P : ℝ → ℕ → Prop) (h0 : ∀ z, P z 0)
    (hn : ∀ n z y, z ≤ y → P y n → P z n)
    (hB : ∃ z, ∀ n, P z n → n ≤ B) :
    ∃ V : ℕ, V ≤ B ∧ (∀ z, P z V) ∧ ∃ z, ∀ n, P z n → n ≤ V := by
  let Q (N : ℕ) := ∃ z, ∀ n, P z n → n ≤ N
  have he : ∃ N, Q N := ⟨B,hB⟩
  refine ⟨Nat.find he,Nat.find_min' he hB,?_,Nat.find_spec he⟩
  intro z
  obtain ⟨y,hy⟩ := Nat.find_spec he
  by_cases h : Nat.find he = 0
  · rw [h]
    exact h0 _
  have h' := Nat.find_min he (show Nat.find he - 1 < Nat.find he by omega)
  unfold Q at h'
  push Not at h'
  obtain ⟨n,hp,hl⟩ := h' (max z y)
  have hu := hy _ (hn _ _ _ (le_max_right _ _) hp)
  rw [show Nat.find he = n by omega]
  exact hn _ _ _ (le_max_left _ _) hp

/-- A bounded exponential envelope forces a slow step after any large value. -/
theorem slow_step {V : ℕ → ℕ} (h : ∀ t, V t ≤ M*2^t)
    (hbig : ∀ s, ∃ t, s ≤ V t) (R N : ℕ) :
    ∃ t, N < V t ∧ V (t+R) ≤ 2^(R+1)*V t := by
  obtain ⟨t,ht⟩ := hbig (N+1)
  by_contra! hn
  have hh (n : ℕ) : N < V (t+n*R) ∧ (n+1)*2^(n*R) ≤ V (t+n*R) := by
    induction n with
    | zero => simp; omega
    | succ n ih =>
      rw [Nat.succ_mul,← Nat.add_assoc]
      have hs := hn _ ih.1
      have h2 : 0 < 2^(R+1) := by positivity
      refine ⟨ih.1.trans_le ((Nat.le_mul_of_pos_left _ h2).trans hs.le),?_⟩
      calc
        _ = (n+2)*2^R*2^(n*R) := by rw [pow_add]; ring
        _ ≤ ((n+1)*2)*2^R*2^(n*R) := by gcongr; omega
        _ = 2^(R+1)*((n+1)*2^(n*R)) := by rw [pow_succ]; ring
        _ ≤ _ := (Nat.mul_le_mul_left _ ih.2).trans hs.le
  let n := M*2^t
  have hh' := (hh n).2.trans (h _)
  rw [pow_add,← Nat.mul_assoc] at hh'
  exact (Nat.lt_succ_self n).not_ge (Nat.le_of_mul_le_mul_right hh' (by positivity))

theorem Least.peaks (hl : Least f a₀) (hf : ∀ d, f d ≤ M) :
    ∃ V : ℕ → ℕ, (∀ t, V t ≤ M*2^t) ∧ (∀ s, ∃ t, s ≤ V t) ∧
      (∀ t z, ∃ v, Cof z t v ∧ V t ≤ fresh f a₀ v) ∧
      ∀ t, ∃ z, ∀ v, Cof z t v → fresh f a₀ v ≤ V t := by
  have ha := hl.1
  let P (t : ℕ) (z : ℝ) (n : ℕ) := ∃ v, Cof z t v ∧ n ≤ fresh f a₀ v
  have hB (t : ℕ) : ∃ z, ∀ n, P t z n → n ≤ M*2^t := by
    obtain ⟨z,hz⟩ := hl.exclude t
    refine ⟨z,fun n hn => ?_⟩
    obtain ⟨v,hv,he⟩ := hn
    have hh := fresh_bound ha ha hz hv (M:=M) (fun _ _ _ _ _ _ => hf _)
    rw [Nat.div_self ha,one_mul] at hh
    rw [Nat.mul_comm]
    exact he.trans (hh.trans (Nat.mul_le_mul_right _ hv.card))
  have H (t : ℕ) := peak (P t) (fun z => ⟨1,Cof.one,by simp⟩)
    (fun _ _ _ h ⟨v,hv,he⟩ => ⟨v,hv.weaken h le_rfl,he⟩) (hB t)
  choose V hV using H
  have H' (t) : ∃ z, ∀ v, Cof z t v → fresh f a₀ v ≤ V t := by
    obtain ⟨z,hz⟩ := (hV t).2.2
    exact ⟨z,fun v hv => hz _ ⟨v,hv,le_rfl⟩⟩
  refine ⟨V,fun t => (hV t).1,?_,fun t => (hV t).2.1,H'⟩
  obtain ⟨r,hr⟩ := hl.2.1
  intro s
  obtain ⟨z,hz⟩ := H' (s*r)
  obtain ⟨v,hv,he⟩ := hr.pack ha s z
  rw [mul_one] at he
  exact ⟨s*r,he.trans (hz _ hv)⟩

theorem Least.first (hl : Least f a₀) (hf : ∀ d, f d ≤ M) (R N : ℕ) (hN : M*2^R ≤ N) :
    ∃ V, N < V ∧ Change f a₀ R (V - M*2^R) (2^(R+1)*V) := by
  obtain ⟨V,hu,hb,hv,hz⟩ := hl.peaks hf
  obtain ⟨t,ht,hs⟩ := slow_step hu hb R N
  obtain ⟨y,hy⟩ := hz (t+R)
  obtain ⟨x,hx⟩ := hz R
  refine ⟨V t,ht,change_of_fresh hl.1 ?_⟩
  intro z
  obtain ⟨v,hc,he⟩ := hv t (max z y)
  have h1 : 1 < v := by
    have := hc.pos
    by_contra! hn
    rw [show v = 1 by omega] at he
    simp [fresh] at he
    omega
  refine ⟨v,h1,(hc.weaken (le_max_left _ _) le_rfl).rough,max x y,fun u u' h1 h2 => ?_⟩
  refine ⟨?_,(hy _ ((hc.weaken (le_max_right _ _) le_rfl).mul
    (h1.weaken (le_max_right _ _) le_rfl))).trans hs⟩
  have hg := he.trans (fresh_mono hl.1 hc.pos h1.pos)
  have hle := hx _ (h2.weaken (le_max_left _ _) le_rfl)
  have hum := hu R
  omega

theorem max_mult (hf : ∀ d, f d ≤ M) (he : ∃ a ∈ Icc 1 A, Occurs f a t 1) :
    ∃ m, 0 < m ∧ (∃ a ∈ Icc 1 A, Occurs f a t m) ∧
      ∃ z, ∀ c ∈ Icc 1 A, ∀ w, Cof z t w → 1 < w → f (c*w) ≤ m := by
  obtain ⟨a,ha,ho⟩ := he
  let P (z : ℝ) (n : ℕ) := ∃ c ∈ Icc 1 A, ∃ w, Cof z t w ∧ 1 < w ∧ n ≤ f (c*w)
  have h1 (z) : P z 1 := ⟨a,ha,ho z⟩
  have h0 (z) : P z 0 := by
    obtain ⟨w,hw,h1,_⟩ := ho z
    exact ⟨a,ha,w,hw,h1,Nat.zero_le _⟩
  obtain ⟨m,_,hh,z,hz⟩ := peak P h0
    (fun _ _ _ h ⟨c,hc,w,hw,h1,hn⟩ => ⟨c,hc,w,hw.weaken h le_rfl,h1,hn⟩)
    (B:=M) ⟨0,fun _ ⟨c,_,w,_,_,hn⟩ => hn.trans (hf (c*w))⟩
  exact ⟨m,hz 1 (h1 z),occurrence A hh,z,fun c hc w hw h1 => hz _ ⟨c,hc,w,hw,h1,le_rfl⟩⟩

def cap (B R t : ℕ) := B * 2^((B*2^R+1)*t+R)

theorem Least.bounded (hl : Least f a₀) (hf : ∀ d, f d ≤ M) (hr : R ≤ t)
    (he : ∃ a ∈ Icc 1 (B*a₀), Occurs f a t 1) :
    ∃ a, a₀ ≤ a ∧ a ≤ B*a₀ ∧ Change f a R 1 (cap B R t * M) := by
  obtain ⟨m,hm,⟨a,ha,ho⟩,x,hx⟩ := max_mult hf he
  obtain ⟨ha,hb⟩ := mem_Icc.mp ha
  have ha' : a₀ ≤ a := by
    apply hl.2.2 _ ha t
    intro z
    obtain ⟨w,hw,h1,hf⟩ := ho z
    exact ⟨w,hw,h1,hm.trans_le hf⟩
  have hd : a / a₀ ≤ B := by
    apply Nat.le_of_mul_le_mul_right _ hl.1
    exact (Nat.div_mul_le_self _ _).trans hb
  let s := B*2^R+1
  obtain ⟨y,hy⟩ := hl.exclude (s*t+R)
  refine ⟨a,ha',hb,change_of_fresh ha ?_⟩
  intro z
  obtain ⟨v,hv,he⟩ := ho.pack ha s (max z y)
  have h1 : 1 < v := by
    have := hv.pos
    have hpos : 0 < s*m := Nat.mul_pos (Nat.succ_pos _) hm
    by_contra! hn
    rw [show v = 1 by omega] at he
    simp [fresh] at he
    omega
  refine ⟨v,h1,(hv.weaken (le_max_left _ _) le_rfl).rough,max x y,fun u u' hu hu' => ?_⟩
  constructor
  · have hh := fresh_bound ha hl.1 (hy.weaken (le_max_right x y) (Nat.le_add_left R (s*t)))
      hu' (M:=m) (fun c hc hc' w hw h1 =>
        hx c (mem_Icc.mpr ⟨hc,hc'.trans hb⟩) w (hw.weaken (le_max_left _ _) hr) h1)
    have hs := he.trans (fresh_mono ha hv.pos hu.pos)
    have hh' := hh.trans (Nat.mul_le_mul_right m (Nat.mul_le_mul hd hu'.card))
    unfold s at hs
    rw [Nat.succ_mul] at hs
    omega
  · have hco := (hv.weaken (le_max_right _ _) le_rfl).mul
      (hu.weaken (le_max_right _ _) le_rfl)
    exact (fresh_bound ha hl.1 hy hco (M:=M) (fun _ _ _ _ _ _ => hf _)).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul hd hco.card))
end
end LargeBases
