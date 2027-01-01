module

public import LargeBases.Tails

@[expose] public section
namespace LargeBases
open E257 E257.Sieve Real Finset Filter
noncomputable section
open scoped Classical
variable {f : ℕ → ℕ} {b M J n L U : ℕ}
variable {s : Bool → ℕ} {W H j x B a a₀ N D v : ℕ} {S : Finset ℕ} {T z : ℝ}

def RoomFor (b M B J n L U : ℕ) : Prop :=
  err b (expense B M) n < (L:ℝ)/(b:ℝ)^J ∧
    (U:ℝ)/(b:ℝ)^J + err b (expense B M) n < 1

theorem Match.force (m : Match s W H J N D a v) (ht : Trial s W H J T S)
    (hx : x ∈ S) (hg : Good s W H x) (h : Data f b M)
    (ha : 0 < a₀) (hab : a ≤ B*a₀) (hb : 1 ≤ B) (hj : 0 < J) (hn : n ≤ H)
    (he : Exclude f a₀ (count H) z) (hz : z ≤ exp (rate H*T))
    (hp : ∃ k : ℤ, tail f b (cutAt s W x true) - tail f b (cutAt s W x false) = k)
    (hd : (L:ℝ) ≤ diff f (cutAt s W x true) (cutAt s W x false) J ∧
      diff f (cutAt s W x true) (cutAt s W x false) J ≤ U)
    (hr : RoomFor b M B J n L U) :
    ∃ j, 0 < j ∧ j ≤ n ∧ j ≠ J ∧ ∃ i, 0 < extra f s W j x i := by
  by_contra! hzero
  have hbound (i i' : Bool) :=
    h.estimate hj (expense_nn B M) (n:=n) (y:=cutAt s W x i) (y':=cutAt s W x i')
      (fun j h1 h2 h3 => by
        rw [m.delta ht hx h1 (h2.trans hn) h3,sub_nonpos]
        exact Nat.cast_le.mpr ((hzero j h1 h2 h3 i).trans (Nat.zero_le _)))
      (fun _ h1 => m.outside ht hx hg h ha hab hb he hz i i' (by omega))
  obtain ⟨k,hk⟩ := hp
  have hh := hbound true false
  have hl := hbound false true
  rw [show diff f (cutAt s W x false) (cutAt s W x true) J =
      -diff f (cutAt s W x true) (cutAt s W x false) J by unfold diff; ring, neg_div] at hl
  have hd' := div_le_div_of_nonneg_right hd.1 (by positivity : 0 ≤ (b:ℝ)^J)
  have hd'' := div_le_div_of_nonneg_right hd.2 (by positivity : 0 ≤ (b:ℝ)^J)
  have k1 : (0:ℝ) < k := by linarith [hr.1]
  have k2 : (k:ℝ) < 1 := by linarith [hr.2]
  have : 0 < k := by exact_mod_cast k1
  have : k < 1 := by exact_mod_cast k2
  omega

def Hit (f : ℕ → ℕ) (A n : ℕ) (T : ℝ) (Y : Bool → ℕ → ℕ) (x : ℕ) :=
  ∃ (i : Bool) (j : ℕ), 0 < j ∧ j ≤ n ∧
    ∃ c ∈ Icc 1 A, ∃ w, Cof (exp (rate n*T)) (count n) w ∧
      1 < w ∧ Squarefree w ∧ 0 < f (c*w) ∧ c*w ∣ Y i x+j

def Rich (f : ℕ → ℕ) (A n : ℕ) :=
  ∀ᶠ T : ℝ in atTop, ∃ (S : Finset ℕ) (Y : Bool → ℕ → ℕ),
    density T ≤ (S.card:ℝ) ∧ (∀ i, Function.Injective (Y i)) ∧
    (∀ x ∈ S, ∀ i, (Y i x:ℝ) ≤ 2 * exp T) ∧ ∀ x ∈ S, Hit f A n T Y x

theorem Match.hit (m : Match s W H J N D a v) (ht : Trial s W H J T S)
    (hx : x ∈ S) (hg : Good s W H x) (hn : n ≤ H)
    (he : Exclude f a₀ (count H) z) (hz : z ≤ exp (rate H*T))
    (ex : ∃ j, 0 < j ∧ j ≤ n ∧ j ≠ J ∧ ∃ i, 0 < extra f s W j x i) :
    (∃ j, 0 < j ∧ j ≤ n ∧ j ≠ J) ∧ a₀ ≤ H * scale n ∧
      Hit f (scale n * a) n T (fun i x => cutAt s W x i) x := by
  obtain ⟨j,hj,hjn,hne,i,hi⟩ := ex
  have hjh := hjn.trans hn
  have hp := part_pos s W false hj
  have hu := ht.cof hx i hj hjh le_rfl
  obtain ⟨c,hc,w,hw,h1,hf⟩ := fresh_pos hp hu.pos hi
  have hcp := Nat.pos_of_mem_divisors hc
  have hcd := (Nat.mem_divisors.mp hc).1
  have hwd := (Nat.mem_divisors.mp hw).1
  have hcl := Nat.le_of_dvd hp hcd
  have hlow := he c hcp w ((hu.of_dvd hwd).weaken hz le_rfl) h1 hf
  obtain ⟨ha,hh⟩ := m.small j hj hjh hne
  refine ⟨⟨j,hj,hjn,hne⟩,hlow.trans (hcl.trans (hh.trans (Nat.mul_le_mul_left _ (scale_mono hjn)))),
    i,j,hj,hjn,c,mem_Icc.mpr ⟨hcp,?_⟩,w,(ht.cof hx i hj hjn hn).of_dvd hwd,
    h1,Squarefree.squarefree_of_dvd hwd (hg.1 i j hj hjh),hf,?_⟩
  · rw [Nat.mul_comm]
    exact hcl.trans (ha.trans (Nat.mul_le_mul_left _ (scale_mono hjn)))
  · rw [split_at,m.off hj hjh hne i]
    exact mul_dvd_mul hcd hwd

theorem Data.compare (h : Data f b M) (hl : Least f a₀)
    (ha : a₀ ≤ a) (hab : a ≤ B*a₀) (hb : 1 ≤ B)
    (hc : Change f a (count 1) L U) (hj : 0 < J) (hJ : J ≤ H) (hn : n ≤ H)
    (hr : RoomFor b M B J n L U) :
    (∃ j, 0 < j ∧ j ≤ n ∧ j ≠ J) ∧ a₀ ≤ H * scale n ∧ Rich f (scale n * a) n := by
  obtain ⟨N,D,hd,hp⟩ := h.period
  obtain ⟨v,hv,hv',y,hy⟩ := hc ((8*H+a+D:ℕ):ℝ)
  obtain ⟨s,W,m⟩ := make_match (hl.1.trans_le ha) (by omega : 0 < v) hj hJ hd hv' N
  obtain ⟨z,he⟩ := hl.exclude (count H)
  have hh := hj.trans_le hJ
  have ht : ∀ᶠ T : ℝ in atTop, ∃ S, Trial s W H J T S ∧
      ∀ x ∈ S, Good s W H x → (∃ j, 0 < j ∧ j ≤ n ∧ j ≠ J) ∧ a₀ ≤ H * scale n ∧
        Hit f (scale n * a) n T (fun i x => cutAt s W x i) x := by
    filter_upwards [m.grid.trial hh J, (rises hh).eventually (eventually_ge_atTop z),
      (rises (by decide : 0 < 1)).eventually (eventually_ge_atTop y)] with T hT hz hy'
    obtain ⟨S,hs⟩ := hT
    refine ⟨S,hs,?_⟩
    intro x hx hg
    apply m.hit hs hx hg hn he hz
    have high (i) : N ≤ cutAt s W x i := (m.high i).trans (Nat.le_add_right _ _)
    refine m.force hs hx hg h hl.1 hab hb hj hn he hz
      (hp _ _ (high true) (high false) (m.eq.add_right (W*x))) ?_ hr
    have hu := hy _ _ ((hs.center hx true hj hJ).weaken hy' le_rfl)
      ((hs.center hx false hj hJ).weaken hy' le_rfl)
    rw [diff,split_at,split_at s W J x false,m.first,m.second,le_sub_iff_add_le,
      sub_le_iff_le_add]
    exact_mod_cast hu
  obtain ⟨T,S,hs,hhit⟩ := ht.exists
  obtain ⟨x,hx,hg⟩ := hs.some hh
  obtain ⟨hj',ha',_⟩ := hhit x hx hg
  refine ⟨hj',ha',?_⟩
  filter_upwards [ht] with T hT
  obtain ⟨S,hs,hhit⟩ := hT
  refine ⟨S.filter (Good s W H),fun i x => cutAt s W x i,hs.good hh,?_,
    fun x hx i => hs.cuts (mem_filter.mp hx).1 i,fun x hx =>
      hhit x (mem_filter.mp hx).1 (mem_filter.mp hx).2 |>.2.2⟩
  intro _ _ _ heq
  exact Nat.eq_of_mul_eq_mul_left m.grid.pos (Nat.add_left_cancel heq)

theorem Rich.occurs {A : ℕ} (hr : Rich f A n) (hn : 0 < n) :
    ∃ c ∈ Icc 1 A, Occurs f c (count n) 1 := by
  apply occurrence
  intro z
  obtain ⟨T,⟨S,Y,hs,_,_,hh⟩,hz⟩ := (hr.and ((rises hn).eventually
    (eventually_ge_atTop z))).exists
  obtain ⟨x,hx⟩ := card_pos.mp (Nat.cast_pos.mp ((density_pos T).trans_le hs))
  obtain ⟨_,_,_,_,c,hc,w,hw,h1,_,hf,_⟩ := hh x hx
  exact ⟨c,hc,w,hw.weaken hz le_rfl,h1,hf⟩

theorem Rich.increase {A A' : ℕ} (hr : Rich f A n) (hle : A ≤ A') : Rich f A' n := by
  filter_upwards [hr] with T hT
  obtain ⟨S,Y,hs,hi,hu,hh⟩ := hT
  refine ⟨S,Y,hs,hi,hu,?_⟩
  intro x hx
  obtain ⟨i,j,hj,hj',c,hc,hw⟩ := hh x hx
  exact ⟨i,j,hj,hj',c,mem_Icc.mpr ⟨(mem_Icc.mp hc).1,(mem_Icc.mp hc).2.trans hle⟩,hw⟩
end
end LargeBases
