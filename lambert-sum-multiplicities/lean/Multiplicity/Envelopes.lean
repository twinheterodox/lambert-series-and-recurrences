module
public import Multiplicity.Truncate

@[expose] public section
namespace Multiplicity.Primes
open Finset E257.Sieve Real
noncomputable section

def density (R : Rules) (s : Bands) := avoid (prob R) (mods s)

variable {F : Distribution} {R I : Rules} {s : Bands} {B : Band} {E D A X : ℝ}

structure Conditions (F : Distribution) (R I : Rules) (s : Bands) : Prop where
  valid : Valid I s
  reduced : ∀ p ∈ mods s, Reduced F R p
  major : ∀ p ∈ mods s, prob R p ≤ frac I p

theorem Conditions.tail (h : Conditions F R I (B::s)) : Conditions F R I s :=
  ⟨h.valid.tail,fun p hp => h.reduced p (by simp [hp]),fun p hp => h.major p (by simp [hp])⟩

theorem Conditions.probs (h : Conditions F R I s) (p : ℕ) (hp : p ∈ mods s) :
    0 ≤ prob R p ∧ prob R p ≤ 1/2 :=
  ⟨by unfold prob; positivity,(h.major p hp).trans (valid_frac h.valid p hp).2⟩

theorem Conditions.pos (h : Conditions F R I s) : 0 < density R s :=
  (Real.exp_pos _).trans_le (lower_prod h.probs)

theorem Conditions.brackets (h : Conditions F R I (B::s)) :
    avoid (prob R) B.ps ≤ B.hi (prob R) ∧ B.lo (prob R) ≤ avoid (prob R) B.ps ∧
    B.hi (prob R) - B.lo (prob R) ≤ 2*B.eps*B.hi (prob R) := by
  have hp : ∀ p ∈ B.ps, 0 ≤ prob R p ∧ prob R p ≤ 1/2 :=
    fun p hm => h.probs p (by simp [hm])
  have hd : load (prob R) B.ps ≤ load (frac I) B.ps := by
    suffices ∀ L : List ℕ, (∀ p ∈ L, prob R p ≤ frac I p) → load (prob R) L ≤ load (frac I) L from
      this B.ps (fun p hm => h.major p (by simp [hm]))
    intro L
    induction L with
    | nil => intro; exact le_rfl
    | cons p L ih =>
      intro hl
      rw [List.forall_mem_cons] at hl
      exact add_le_add hl.1 (ih hl.2)
  have ht := bracket (f:=prob R) (L:=B.ps)
    (fun p hn => ⟨(hp p hn).1,by linarith [(hp p hn).2]⟩) B.order
  refine ⟨ht.2,ht.1,?_⟩
  have aux (k : ℕ) (hk : 2*B.order ≤ k) :
      |tr (prob R) k B.ps - avoid (prob R) B.ps| ≤ B.eps * B.hi (prob R) := by
    have hc : 4 * load (prob R) B.ps ≤ (k:ℝ)/2 - B.precision/2 := by
      have hi : (2:ℝ)*B.order ≤ k := by exact_mod_cast hk
      linarith [(h.valid.band B (by simp)).2]
    have ha := tr_relative hp hc
    rw [Band.eps,one_div,inv_mul_eq_div]
    exact (le_div_iff₀ (by positivity)).mpr (ha.trans ht.2)
  have h1 := (abs_le.mp (aux (2*B.order) le_rfl)).2
  have h2 := (abs_le.mp (aux (2*B.order+1) (by omega))).1
  change B.hi (prob R) - avoid (prob R) B.ps ≤ _ at h1
  change _ ≤ B.lo (prob R) - avoid (prob R) B.ps at h2
  linarith

theorem density_cons : density R (B::s) = avoid (prob R) B.ps * density R s := by
  simp [density,avoid]

structure Bound (F : Distribution) (R : Rules) (s : Bands) (E D : ℝ) where
  U : Weight
  D₁ : Weight
  u : ℝ
  d : ℝ
  above : ∀ x, out R s x ≤ U x
  gap : ∀ x, U x - out R s x ≤ D₁ x
  upper : Good F (mods s).prod U u E D
  err : Good F (mods s).prod D₁ d E D
  major : density R s ≤ u
  small : d ≤ loss s * u

theorem transfer_block {w : Weight} {v : ℝ} (h : Conditions F R I (B::s))
    (he : 0 ≤ E) (hd : 0 ≤ D) (ha : 1 ≤ A) (hx : 1 ≤ X)
    (hb : ∀ p ∈ B.ps, ((R p).card:ℝ) ≤ A ∧ (p:ℝ) ≤ X)
    (hw : Good F (mods s).prod w v E D) (k : ℕ) (hk : k ≤ 2*B.order+1) :
    Good F (mods (B::s)).prod (fun x => tr (fun p => hit R p x) k B.ps * w x)
      (tr (prob R) k B.ps * v) (A^(2*B.order+1)*E) (X^(2*B.order+1)*D) := by
  have hpr : ∀ p ∈ B.ps, Nat.Prime p := fun p hp => h.valid.prime p (by simp [hp])
  have hq : 0 < (mods s).prod := List.prod_pos (fun p hp => (h.tail.valid.prime p hp).pos)
  have hu := List.nodup_append.mp (show (B.ps ++ mods s).Nodup by rw [← mods_cons]; exact h.valid.once)
  have hc : B.ps.prod.Coprime (mods s).prod := by
    apply Nat.coprime_list_prod_left_iff.mpr
    intro p hp
    apply Nat.coprime_list_prod_right_iff.mpr
    intro i hi
    exact (Nat.coprime_primes (hpr p hp) (h.tail.valid.prime i hi)).mpr
      (hu.2.2 p hp i hi)
  rw [mods_cons,List.prod_append]
  exact (hw.truncate he hd ha hx hq (fun p hp => ⟨h.reduced p (by simp [hp]),hb p hp⟩)
    hpr hu.1 hc k).grow (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ ha hk) he)
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx hk) hd)

def Bound.init (F : Distribution) (R : Rules) (hd : 1 ≤ D) : Bound F R [] 1 D where
  U := fun _ => 1
  D₁ := fun _ => 0
  u := 1
  d := 0
  above _ := le_rfl
  gap _ := sub_self _ |>.le
  upper := (start F).grow le_rfl hd
  err := by intro m a _ _ _ _ _; simpa [count] using bank_nn F m (mods []).prod
  major := le_rfl
  small := by simp [loss]

def Bound.advance {E' D' : ℝ} (h : Conditions F R I (B::s)) (z : Bound F R s E D)
    (he : 0 ≤ E) (hd : 0 ≤ D) (ha : 1 ≤ A) (hx : 1 ≤ X)
    (hb : ∀ p ∈ B.ps, ((R p).card:ℝ) ≤ A ∧ (p:ℝ) ≤ X)
    (he' : 3*A^(2*B.order+1)*E ≤ E') (hd' : X^(2*B.order+1)*D ≤ D') :
    Bound F R (B::s) E' D' := by
  let H := fun x => B.hi (fun p => hit R p x)
  let L := fun x => B.lo (fun p => hit R p x)
  obtain ⟨hm,_,hgap⟩ := h.brackets
  have h0 := (Real.exp_pos _).le.trans (lower_prod (L:=B.ps) (f:=prob R)
    (fun p hp => h.probs p (by simp [hp])))
  have hv := h.tail.pos.le
  have hU := hv.trans z.major
  have hH := h0.trans hm
  have hcost : 0 ≤ A^(2*B.order+1)*E := by positivity
  refine ⟨fun x => H x*z.U x,fun x => H x*z.D₁ x + (H x*z.U x-L x*z.U x),
    B.hi (prob R)*z.u,B.hi (prob R)*z.d+(B.hi (prob R)*z.u-B.lo (prob R)*z.u),
    ?_,?_,?_,?_,?_,?_⟩
  · intro x
    rw [out_cons]
    have htop := bracket (L:=B.ps) (f:=fun p => hit R p x) (fun p _ => hit_mem R x p) B.order
    have hm' := (avoid_mem (L:=B.ps) (f:=fun p => hit R p x) (fun p _ => hit_mem R x p)).1
    exact mul_le_mul htop.2 (z.above x) (out_nonneg R s x) (hm'.trans htop.2)
  · intro x
    rw [out_cons]
    have htop := bracket (L:=B.ps) (f:=fun p => hit R p x) (fun p _ => hit_mem R x p) B.order
    exact gap_combine (avoid_mem (fun p _ => hit_mem R x p)).1 (out_nonneg R s x)
      htop.1 htop.2 (z.above x) (z.gap x)
  · exact (transfer_block h he hd ha hx hb z.upper _ (Nat.le_succ _)).grow (by linarith) hd'
  · refine ((transfer_block h he hd ha hx hb z.err _ (Nat.le_succ _)).add
      ((transfer_block h he hd ha hx hb z.upper _ (Nat.le_succ _)).sub
      (transfer_block h he hd ha hx hb z.upper _ le_rfl))).grow (by linarith) hd'
  · rw [density_cons]; exact mul_le_mul hm z.major hv hH
  · rw [loss_cons]
    have h1 := mul_le_mul_of_nonneg_right hgap hU
    have h2 := mul_le_mul_of_nonneg_left z.small hH
    linarith

end
end Multiplicity.Primes
