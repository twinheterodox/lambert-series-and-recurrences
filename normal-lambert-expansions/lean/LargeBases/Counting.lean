module

public import LargeBases.Parameters

@[expose] public section
namespace LargeBases
open E257 E257.Sieve Real Finset Filter
noncomputable section
open scoped Classical
variable {f : ℕ → ℕ} {A n d j x e c h w : ℕ} {T β : ℝ} {S : Finset ℕ} {Y : Bool → ℕ → ℕ}

/-- Exponents with a fixed cofactor and exactly h distinct large prime factors
    in the remaining squarefree part. -/
def layer (f : ℕ → ℕ) (c h : ℕ) (β : ℝ) (x : ℕ) : Finset ℕ :=
  (Icc 1 x).filter fun d => x < 2*d ∧ 0 < f d ∧ ∃ w, d = c*w ∧ Squarefree w ∧
    w.primeFactorsList.length = h ∧ ∀ p : ℕ, p.Prime → p ∣ w → (x:ℝ)^β < p

def size (C : ℝ) (x : ℕ) : ℝ := x * exp (-C * (log (log x))^2)

def slices (f : ℕ → ℕ) (c h : ℕ) (β C : ℝ) :=
  ∃ᶠ x : ℕ in atTop, size C x ≤ ((layer f c h β x).card:ℝ)

theorem few_multiples (g : ℕ → ℕ) (hi : Function.Injective g)
    (hb : ∀ z ∈ S, (g z:ℝ) ≤ 2 * exp T) (hj : 0 < j) (hj' : (j:ℝ) ≤ exp T)
    (hx : x < 2*d) :
    ((S.filter fun z => d ∣ g z+j).card:ℝ)*x ≤ 6 * exp T := by
  have hd : 0 < d := by omega
  have hd' : (0:ℝ) < d := by positivity
  let N := 3*exp T/d
  have hN : 0 ≤ N := by unfold N; positivity
  have hcard : (S.filter fun z => d ∣ g z+j).card ≤ (Icc 1 ⌊N⌋₊).card := by
    apply card_le_card_of_injOn (fun z => (g z+j)/d)
    · intro z hz
      obtain ⟨hs,hw⟩ := mem_filter.mp hz
      have h1 : 0 < (g z+j)/d := Nat.div_pos (Nat.le_of_dvd (by omega) hw) hd
      refine mem_Icc.mpr ⟨h1,Nat.le_floor ((le_div_iff₀ hd').2 ?_)⟩
      rw [← Nat.cast_mul,Nat.div_mul_cancel hw,Nat.cast_add]
      linarith [hb z hs]
    · intro z hz t ht heq
      have he := congrArg (· * d) heq
      dsimp only at he
      rw [Nat.div_mul_cancel (mem_filter.mp hz).2,Nat.div_mul_cancel (mem_filter.mp ht).2] at he
      exact hi (Nat.add_right_cancel he)
  rw [Nat.card_Icc,Nat.add_sub_cancel] at hcard
  have hx' : (x:ℝ) ≤ 2*d := by exact_mod_cast hx.le
  refine (mul_le_mul ((Nat.cast_le.mpr hcard).trans (Nat.floor_le hN))
    hx' (Nat.cast_nonneg _) hN).trans_eq ?_
  unfold N
  field_simp
  ring

theorem few_offsets (g : ℕ → ℕ) (hi : Function.Injective g)
    (hb : ∀ z ∈ S, (g z:ℝ) ≤ 2 * exp T) (hj : 0 < j) (hj' : (j:ℝ) ≤ exp T)
    (E : Finset ℕ) (he : ∀ d ∈ E, x < 2*d) :
    ((S.filter fun z => ∃ d ∈ E, d ∣ g z+j).card:ℝ)*x ≤ E.card * (6 * exp T) := by
  let F := fun d => S.filter fun z => d ∣ g z+j
  have hs : (S.filter fun z => ∃ d ∈ E, d ∣ g z+j) ⊆ E.biUnion F := by
    intro z hz
    obtain ⟨hs,d,hd,hz'⟩ := mem_filter.mp hz
    exact mem_biUnion.mpr ⟨d,hd,mem_filter.mpr ⟨hs,hz'⟩⟩
  refine (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr ((card_le_card hs).trans card_biUnion_le)) (Nat.cast_nonneg x)).trans ?_
  rw [Nat.cast_sum,sum_mul]
  simpa using (sum_le_sum (s:=E) (fun d hd => few_multiples g hi hb hj hj' (he d hd)))

theorem largest {ι : Type*} (G : Finset ι) (P : ι → ℕ → Prop)
    (hs : S.Nonempty) (hp : ∀ z ∈ S, ∃ i ∈ G, P i z) :
    ∃ i ∈ G, S.card ≤ G.card * (S.filter (P i)).card ∧ ∃ z ∈ S, P i z := by
  obtain ⟨z,hz⟩ := hs
  obtain ⟨i,hi,_⟩ := hp z hz
  let F := fun i => S.filter (P i)
  obtain ⟨g,hg,hmax⟩ := exists_max_image G (fun i => (F i).card) ⟨i,hi⟩
  have hsub : S ⊆ G.biUnion F := by
    intro x hx
    obtain ⟨k,hk,hk'⟩ := hp x hx
    exact mem_biUnion.mpr ⟨k,hk,mem_filter.mpr ⟨hx,hk'⟩⟩
  have he : S.card ≤ G.card * (F g).card := by
    refine ((card_le_card hsub).trans card_biUnion_le).trans ?_
    simpa using sum_le_sum (s:=G) (fun i hi => hmax i hi)
  have hh : 0 < (F g).card := Nat.pos_of_mul_pos_left ((card_pos.mpr ⟨z,hz⟩).trans_le he)
  obtain ⟨x,hx⟩ := card_pos.mp hh
  exact ⟨g,hg,he,x,mem_filter.mp hx⟩

abbrev Label := ℕ × ℕ × Bool × ℕ × ℕ
def groups (A n : ℕ) (T : ℝ) : Finset Label :=
  Icc 1 A ×ˢ Icc 1 (count n) ×ˢ univ ×ˢ Icc 1 n ×ˢ Icc 1 ⌊2*T/log 2⌋₊

def covers (f : ℕ → ℕ) (n : ℕ) (Y : Bool → ℕ → ℕ) (T : ℝ) : Label → ℕ → Prop
  | (c,h,i,j,e), z => exp (rate n*T) < (↑(2^e:ℕ):ℝ) ∧
    ∃ d ∈ layer f c h (rate n/2) (2^e), d ∣ Y i z+j

theorem dyadic (hd : 1 < d) (hd' : (d:ℝ) ≤ 3*exp T) (ht : log 6 ≤ T) :
    ∃ e ∈ Icc 1 ⌊2*T/log 2⌋₊, d ≤ 2^e ∧ 2^e < 2*d ∧ log (↑(2^e:ℕ):ℝ) ≤ 2*T := by
  let k := Nat.clog 2 d
  have hk : 0 < k := Nat.clog_pos (by decide) hd
  have hu : 2^k < 2*d := by
    have he := Nat.pow_pred_clog_lt_self 2 hd
    change 2^k.pred < d at he
    rw [← Nat.succ_pred_eq_of_pos hk,pow_succ']
    exact Nat.mul_lt_mul_of_pos_left he (by decide)
  have hx : log (↑(2^k:ℕ):ℝ) ≤ 2*T := by
    apply (log_le_iff_le_exp (by positivity)).mpr
    have h6 : 6 ≤ exp T := (log_le_iff_le_exp (by norm_num)).mp ht
    have hl : (↑(2^k:ℕ):ℝ) ≤ 2*d := by exact_mod_cast hu.le
    rw [two_mul,exp_add]
    nlinarith [exp_pos T]
  refine ⟨k,mem_Icc.mpr ⟨hk,Nat.le_floor ?_⟩,Nat.le_pow_clog (by decide) d,hu,hx⟩
  rw [Nat.cast_pow,Nat.cast_ofNat,log_pow] at hx
  exact (le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mpr hx

theorem Hit.covers {z : ℕ} (hh : Hit f A n T Y z) (hn : 0 < n)
    (hu : ∀ i, (Y i z:ℝ) ≤ 2 * exp T) (ht : log 6 ≤ T) (hn' : (n:ℝ) ≤ exp T) :
    ∃ g ∈ groups A n T, LargeBases.covers f n Y T g z := by
  obtain ⟨i,j,hj,hj',c,hc,w,hw,h1,hs,hf,hd⟩ := hh
  have hcl := (mem_Icc.mp hc).1
  have hlow := Nat.le_mul_of_pos_left w hcl
  have hhigh : (↑(c*w:ℕ):ℝ) ≤ 3*exp T := by
    refine (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.add_pos_right _ hj) hd)).trans ?_
    rw [Nat.cast_add]
    linarith [hu i, (Nat.cast_le.mpr hj').trans hn']
  obtain ⟨e,he,hdx,hxd,hlog⟩ := dyadic (h1.trans_le hlow) hhigh ht
  have hΩ : 0 < Ω w := List.length_pos_iff.mpr ((Nat.primeFactorsList_ne_nil w).mpr h1)
  refine ⟨(c,Ω w,i,j,e),mem_product.mpr ⟨hc,mem_product.mpr ⟨mem_Icc.mpr ⟨hΩ,hw.len⟩,
    mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨mem_Icc.mpr ⟨hj,hj'⟩,he⟩⟩⟩⟩,
    (hw.large h1).trans_le (Nat.cast_le.mpr (hlow.trans hdx)),c*w,
    mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,hdx⟩,hxd,hf,w,rfl,hs,rfl,?_⟩,hd⟩
  intro p hp hpd
  apply lt_of_le_of_lt _ (hw.rough p hp hpd)
  rw [rpow_def_of_pos (by positivity)]
  exact exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left hlog (rate_pos hn).le])

theorem group_bound (A n : ℕ) :
    ∀ᶠ T : ℝ in atTop, (groups A n T).card * (6:ℝ) ≤ exp (2*(log T)^2) := by
  let K := (A:ℝ)*count n*2*n*6*(2/log 2)
  have hl : 0 < log 2 := log_pos (by norm_num)
  filter_upwards [eventually_ge_atTop K,eventually_gt_atTop 0,
    tendsto_log_atTop.eventually (eventually_ge_atTop 1)] with T hK ht hh
  have hf := Nat.floor_le (show 0 ≤ 2*T/log 2 by positivity)
  have hi : T^2 ≤ exp (2*(log T)^2) := by
    apply (log_le_iff_le_exp (by positivity)).mp
    rw [log_pow,Nat.cast_ofNat]
    nlinarith
  simp only [groups,card_product,Nat.card_Icc,Nat.add_sub_cancel,card_univ,
    Fintype.card_bool,Nat.cast_mul,Nat.cast_ofNat]
  refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_right hK ht.le) (by rw [← sq]; exact hi))
  unfold K
  calc
    _ ≤ (A:ℝ) * (count n * (2 * (n * (2*T/log 2)))) * 6 := by gcongr
    _ = _ := by ring

theorem log_scale (hn : 0 < n) (T : ℝ) (ht : 0 < T)
    (he : -2*log (rate n) ≤ log T) (hx : exp (rate n*T) < (x:ℝ)) :
    (log T)^2 ≤ 4*(log (log x))^2 := by
  have hr := rate_pos hn
  have hl := log_lt_log (exp_pos _) hx
  rw [log_exp] at hl
  have hlog := log_lt_log (show 0 < rate n*T by positivity) hl
  rw [log_mul hr.ne' ht.ne'] at hlog
  have hm : rate n ≤ 1 := by
    have h1 : (1:ℝ) ≤ (n:ℝ)^4 := one_le_pow₀ (by exact_mod_cast hn)
    unfold rate
    rw [div_le_one₀ (by positivity)]
    linarith
  have hp := log_nonpos hr.le hm
  nlinarith [mul_nonneg (show 0 ≤ 2*log (log x) - log T by linarith)
    (show 0 ≤ 2*log (log x) + log T by linarith)]

theorem squeeze {G F D : ℕ} (hg : (G:ℝ)*6 ≤ exp (2*(log T)^2))
    (hl : (log T)^2 ≤ 4*(log (log x))^2)
    (h1 : density T ≤ (G:ℝ)*F) (h2 : (F:ℝ)*x ≤ (D:ℝ)*(6*exp T)) :
    size 44000008 x ≤ D := by
  have hm : density T*x ≤ (D:ℝ) * exp (T+2*(log T)^2) := by
    calc
      _ ≤ (G:ℝ)*((F:ℝ)*x) := by rw [← mul_assoc]; gcongr
      _ ≤ (G:ℝ)*((D:ℝ)*(6*exp T)) := by gcongr
      _ = (D:ℝ) * exp T * (G*6) := by ring
      _ ≤ (D:ℝ) * exp T * exp (2*(log T)^2) := by gcongr
      _ = _ := by rw [exp_add,mul_assoc]
  apply le_of_mul_le_mul_right _ (exp_pos (T+2*(log T)^2))
  refine le_trans ?_ hm
  rw [size,density,mul_assoc,← exp_add,mul_comm (exp _)]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (Nat.cast_nonneg _)

theorem Rich.supply (hr : Rich f A n) (hn : 0 < n) :
    ∀ᶠ T : ℝ in atTop, ∃ c ∈ Icc 1 A, ∃ h ∈ Icc 1 (count n), ∃ x : ℕ,
      exp (rate n*T) < (x:ℝ) ∧ size 44000008 x ≤ ((layer f c h (rate n/2) x).card:ℝ) := by
  filter_upwards [hr,group_bound A n,eventually_ge_atTop (log 6),
    tendsto_exp_atTop.eventually (eventually_ge_atTop (n:ℝ)),eventually_gt_atTop 0,
    tendsto_log_atTop.eventually (eventually_ge_atTop (-2*log (rate n)))] with T ht hg h6 he hp hl
  obtain ⟨S,Y,hs,hi,hu,hh⟩ := ht
  have hpos := card_pos.mp (Nat.cast_pos.mp ((density_pos T).trans_le hs))
  obtain ⟨⟨c,h,i,j,e⟩,hmem,hk,z,_,hx,_⟩ := largest (groups A n T) (covers f n Y T) hpos
    (fun z hz => (hh z hz).covers hn (hu z hz) h6 he)
  simp only [groups,mem_product] at hmem
  obtain ⟨hc,hh',_,hj,_⟩ := hmem
  obtain ⟨hj1,hj2⟩ := mem_Icc.mp hj
  refine ⟨c,hc,h,hh',2^e,hx,squeeze hg (log_scale hn T hp hl hx)
    (hs.trans (by rw [← Nat.cast_mul]; exact Nat.cast_le.mpr hk)) ?_⟩
  have hs' : S.filter (covers f n Y T (c,h,i,j,e)) ⊆
      S.filter (fun z => ∃ d ∈ layer f c h (rate n/2) (2^e), d ∣ Y i z+j) := by
    intro y hy
    exact mem_filter.mpr ⟨(mem_filter.mp hy).1,(mem_filter.mp hy).2.2⟩
  exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hs')) (Nat.cast_nonneg _)).trans
    (few_offsets (Y i) (hi i) (fun z hz => hu z hz i) hj1 ((Nat.cast_le.mpr hj2).trans he)
      _ (fun _ hd => (mem_filter.mp hd).2.1))

theorem Rich.fixed (hr : Rich f A n) (hn : 0 < n) :
    ∃ c ∈ Icc 1 A, ∃ h ∈ Icc 1 (count n), slices f c h (rate n/2) 44000008 := by
  by_contra! hno
  have hev : ∀ᶠ x : ℕ in atTop, ∀ c ∈ Icc 1 A, ∀ h ∈ Icc 1 (count n),
      ¬ size 44000008 x ≤ ((layer f c h (rate n/2) x).card:ℝ) := by
    apply (eventually_all_finset _).mpr
    intro c hc
    apply (eventually_all_finset _).mpr
    intro h hh
    exact not_frequently.mp (hno c hc h hh)
  obtain ⟨X,hX⟩ := eventually_atTop.1 hev
  obtain ⟨T,⟨c,hc,h,hh,x,hx,hq⟩,ht⟩ := ((hr.supply hn).and
    ((rises hn).eventually (eventually_ge_atTop (X:ℝ)))).exists
  exact hX x (Nat.cast_le.mp (ht.trans hx.le)) c hc h hh hq

def omegaLayer (f : ℕ → ℕ) (s x : ℕ) : Finset ℕ :=
  (Icc 1 x).filter fun d => x < 2*d ∧ 0 < f d ∧ d.primeFactorsList.length = s

theorem layer_subset (hc : 0 < c) :
    layer f c h β x ⊆ omegaLayer f (Ω c + h) x := by
  intro d hd
  obtain ⟨hd',hx,hf,w,rfl,_,rfl,_⟩ := mem_filter.mp hd
  have hw : 0 < w := Nat.pos_of_mul_pos_left (mem_Icc.mp hd').1
  exact mem_filter.mpr ⟨hd',hx,hf,Ω_mul hc hw⟩

theorem power_bound (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x : ℕ in atTop, (x:ℝ)^(1-ε) < size C x := by
  have ht := tendsto_log_atTop.comp (tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have hl := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero 2).comp ht).const_mul C
  rw [mul_zero] at hl
  filter_upwards [hl.eventually (gt_mem_nhds he),eventually_gt_atTop (1:ℕ)] with x hh hx
  have hx' : 1 < (x:ℝ) := by exact_mod_cast hx
  have hp := log_pos hx'
  have hp' : 0 < (x:ℝ) := by positivity
  change C*((log (log x))^2*exp (-log (log x))) < ε at hh
  rw [exp_neg,exp_log hp,← mul_assoc,← div_eq_mul_inv,div_lt_iff₀ hp] at hh
  rw [size,rpow_def_of_pos hp']
  have heq : ∀ a : ℝ, x * exp a = exp (log x + a) := by
    intro a
    rw [exp_add,exp_log hp']
  rw [heq,exp_lt_exp]
  linarith

theorem slices.many {C : ℝ} (hs : slices f c h β C) (hc : 0 < c)
    {ε : ℝ} (he : 0 < ε) :
    ∃ᶠ x : ℕ in atTop, (x:ℝ)^(1-ε) < ((omegaLayer f (Ω c+h) x).card:ℝ) := by
  exact (Frequently.and_eventually hs (power_bound C he)).mono
    (fun _ hx => hx.2.trans_le (hx.1.trans (Nat.cast_le.mpr (card_le_card (layer_subset hc)))))

theorem quantitative : ∃ r A : ℕ, ∃ C β : ℝ, 0 < r ∧ 0 < A ∧ 0 < C ∧ 0 < β ∧
    ∀ (f : ℕ → ℕ) (b : ℕ), Data f b b → ∃ c h : ℕ, 0 < c ∧ c ≤ A ∧ 0 < h ∧
      Ω c+h ≤ r ∧ slices f c h β C := by
  obtain ⟨A,n,hA,hn,hf⟩ := necessary
  have hr := rate_pos hn
  refine ⟨A+count n,A,44000008,rate n/2,by omega,hA,by norm_num,by positivity,?_⟩
  intro f b hd
  obtain ⟨c,hc,h,hh,hs⟩ := (hf f b hd).fixed hn
  obtain ⟨hp,hq⟩ := mem_Icc.mp hc
  obtain ⟨hu,hv⟩ := mem_Icc.mp hh
  have hlo : Ω c ≤ 2^Ω c := Nat.lt_two_pow_self.le
  exact ⟨c,h,hp,hq,hu,Nat.add_le_add (hlo.trans ((pow_Ω hp).trans hq)) hv,hs⟩

end
end LargeBases
