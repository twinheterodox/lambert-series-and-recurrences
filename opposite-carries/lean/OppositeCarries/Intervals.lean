module
public import OppositeCarries.Bracket

@[expose] public section

namespace OppositeCarries
open Finset Filter
open scoped Classical Topology
noncomputable section

variable {b D n k : ℕ} {a e : Row} {x : ℝ}

lemma common_start (hb : 2 ≤ b) (hD : b ≤ D+1) (he : Message b e)
    (hx : Common b D 2 x) (hs : ∀ i < 3, a i = 0) : Between b D e a 3 x := by
  obtain ⟨l,u,hl,hu,hr,hr',ht,ht'⟩ := endpoints hb hD he
  have h₁ := upper_tail (n:=2) (k:=b-1) hb hl fun i hi => by have := ht i hi; omega
  have h₂ := lower_tail (n:=2) hb hu fun i hi => ht' i hi
  rw [pref_two hl,Nat.cast_sub (by omega : 1 ≤ b),Nat.cast_one,sub_zero] at h₁
  rw [pref_two hu,Nat.cast_sub hD,Nat.cast_add,Nat.cast_one,sub_zero] at h₂
  exact ⟨⟨l,hl,hr,fun i hi => (hl.start i hi).trans (hs i hi).symm,h₁.trans hx.1⟩,
    ⟨u,hu,hr',fun i hi => (hu.start i hi).trans (hs i hi).symm,hx.2.trans h₂⟩⟩

lemma intersection (hb : 2 ≤ b) (hD : b ≤ D+1) (hn : 2 ≤ n) (ha : Valid D a)
    (h : ∀ u, Valid D u → Before (n+1) u a →
      ∃ v, Valid D v ∧ read b v = read b u ∧ Before (n+1) v u ∧ value v b = x) :
    Common b D n (x-pref b a n) := by
  let u := fun (d i : ℕ) => if i < n+1 then a i else d
  have hu (d : ℕ) : Before (n+1) (u d) a := fun i hi => ite_eq_left hi
  have hv (d : ℕ) (hd : d ≤ D) : Valid D (u d) := by
    refine ⟨fun i hi => (hu d i (by omega)).trans (ha.start i hi),?_⟩
    intro i
    dsimp [u]
    split
    · exact ha.bound _
    · exact hd
  have ht (d : ℕ) (i : ℕ) (hi : n+1 ≤ i) : u d i = d := ite_eq_right (by omega)
  have hp (d : ℕ) : pref b (u d) n = pref b a n :=
    pref_congr fun i hi => hu d i (by omega)
  constructor
  · have hm := hv (b-1) (by omega)
    obtain ⟨v,hv',hr,hh,hx⟩ := h _ hm (hu _)
    have hh' := least_value hb (by omega) hm hv' hr.symm hh.symm
      (fun i hi => by rw [ht _ i hi]; omega)
    have hl := lower_tail (n:=n) hb hm fun i hi => (ht _ i hi).ge
    rw [hp,Nat.cast_sub (by omega : 1 ≤ b),Nat.cast_one] at hl
    linarith
  · have hm := hv (D+1-b) (by omega)
    obtain ⟨v,hv',hr,hh,hx⟩ := h _ hm (hu _)
    have hh' := greatest_value hb hD (by omega) hv' hm hr hh (fun i hi => (ht _ i hi).ge)
    have hl := upper_tail (n:=n) hb hm fun i hi => (ht _ i hi).le
    rw [hp,Nat.cast_sub hD,Nat.cast_add,Nat.cast_one] at hl
    linarith

lemma common_of_all (hb : 2 ≤ b) (hD : b ≤ D+1) (hx : Universal b D x) :
    Common b D 2 x := by
  have ha : Valid D (fun _ => 0) := ⟨fun _ _ => rfl,fun _ => Nat.zero_le _⟩
  suffices Common b D 2 (x-pref b (fun _ => 0) 2) by simpa [pref_two ha] using this
  apply intersection hb hD (by decide) ha
  intro u hu _
  obtain ⟨v,hv,hr,h⟩ := hx _ (read_message hb hu)
  exact ⟨v,hv,hr,fun i hi => (hv.start i hi).trans (hu.start i hi).symm,h⟩

lemma shrink (hb : 2 ≤ b) (ha : Valid D a)
    (h : ∀ n ≥ 3, Between b D e a n x) : value a b = x := by
  have ht : Tendsto (pref b a) atTop (𝓝 (value a b)) :=
    (series hb ha.digits.2).tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)
  have hw : Tendsto (fun n => pref b a n + (D:ℝ)*w b n) atTop (𝓝 (value a b)) := by
    have hw' : Tendsto (w b) atTop (𝓝 0) := by
      apply squeeze_zero' _ _ (show Tendsto (fun n => 2*scale b n) atTop (𝓝 0) by
        simpa using (scale_small hb).const_mul 2)
      · exact (eventually_ge_atTop 1).mono fun i hi => (w_pos hb hi).le
      · exact (eventually_ge_atTop 1).mono fun i hi => (w_est hb hi).1
    simpa using ht.add (hw'.const_mul (D:ℝ))
  refine le_antisymm (le_of_tendsto ht ?_) (ge_of_tendsto hw ?_)
  · filter_upwards [eventually_ge_atTop 2] with n hn
    obtain ⟨l,hl,_,hh,hx⟩ := (h (n+1) (by omega)).1
    have hh' := (pref_error hb hl.digits.2 n).1
    rw [pref_congr (b:=b) (fun i hi => hh i (Nat.lt_succ_of_le hi))] at hh'
    linarith
  · filter_upwards [eventually_ge_atTop 2] with n hn
    obtain ⟨r,hr,_,hh,hx⟩ := (h (n+1) (by omega)).2
    have hh' := upper_tail (n:=n) hb hr fun i _ => hr.bound i
    rw [pref_congr (b:=b) (fun i hi => hh i (Nat.lt_succ_of_le hi))] at hh'
    have hs := width_lt hb (by omega : 0 < n)
    unfold width at hs
    have hg : (2:ℝ) ≤ b := by exact_mod_cast hb
    have hm : mass b n ≤ w b n := by nlinarith [mass_pos hb n]
    linarith [mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α:=ℝ) D)]

lemma rule_success (hb : 2 ≤ b) (hD : b^2 ≤ D) (hk : k = 0 → b^2+b ≤ D+1)
    (he : Message b e) (hx : Between b D e (rule b D k x e) 3 x) :
    Valid D (rule b D k x e) ∧ read b (rule b D k x e) = e ∧ value (rule b D k x e) b = x := by
  have hDb : b ≤ D+1 := by nlinarith
  have hf := rule_fits (x:=x) (k:=k) hb hDb he
  have hv : Valid D (rule b D k x e) :=
    ⟨(hf 3).start,fun i => (hf (i+1)).bounded i (by omega)⟩
  refine ⟨hv,funext fun i => (hf (i+1)).matched i (by omega),shrink (e:=e) hb hv ?_⟩
  intro n hn
  induction n,hn using Nat.le_induction with
  | base => exact hx
  | succ n hn ih =>
    obtain ⟨_,_,hl,hu⟩ := rule_spec hb hDb he hn (rule_eq b D k x e n)
    exact ⟨bracket_low hb hDb hn he (hf _) hl ih.1,bracket_high hb hD hk hn he (hf _) hu ih.2⟩

theorem intervals (hb : 2 ≤ b) (hD : b^2 ≤ D) (he : Message b e) :
    ∃ l u, Valid D l ∧ Valid D u ∧ read b l = e ∧ read b u = e ∧
      (∀ i ≥ 3, l i < b) ∧ (∀ i ≥ 3, D+1-b ≤ u i) ∧
      ∀ x, Realizes b D e x ↔ value l b ≤ x ∧ x ≤ value u b := by
  have hDb : b ≤ D+1 := by nlinarith
  obtain ⟨l,u,hl,hu,hr,hr',ht,ht'⟩ := endpoints hb hDb he
  refine ⟨l,u,hl,hu,hr,hr',ht,ht',fun x => ⟨?_,?_⟩⟩
  · rintro ⟨a,ha,he',rfl⟩
    exact ⟨least_value hb (by decide) hl ha (hr.trans he'.symm)
      (fun i hi => (hl.start i hi).trans (ha.start i hi).symm) ht,
      greatest_value hb hDb (by decide) ha hu (he'.trans hr'.symm)
      (fun i hi => (ha.start i hi).trans (hu.start i hi).symm) ht'⟩
  · intro h
    have hs := (rule_fits (x:=x) (k:=1) hb hDb he 3).start
    exact ⟨rule b D 1 x e,rule_success hb hD (by simp) he
      ⟨⟨l,hl,hr,fun i hi => (hl.start i hi).trans (hs i hi).symm,h.1⟩,
        ⟨u,hu,hr',fun i hi => (hu.start i hi).trans (hs i hi).symm,h.2⟩⟩⟩

theorem strategy_iff (hb : 2 ≤ b) (hD : b^2 ≤ D) (hk : k = 0 → b^2+b ≤ D+1) :
    Strategy b D k x ↔ Common b D 2 x := by
  have hDb : b ≤ D+1 := by nlinarith
  refine ⟨fun h => common_of_all hb hDb h.universal,fun h =>
    ⟨rule b D k x,fun e he => rule_success hb hD hk he ?_,fun _ _ _ _ _ h' => rule_causal h'⟩⟩
  exact common_start hb hDb he h (rule_fits hb hDb he 3).start

theorem universal_iff (hb : 2 ≤ b) (hD : b^2 ≤ D) : Universal b D x ↔ Common b D 2 x :=
  ⟨common_of_all hb (by nlinarith),fun h => ((strategy_iff (k:=1) hb hD (by simp)).mpr h).universal⟩

lemma unit_common (hb : 2 ≤ b) : Common b (b^2) 2 (1/b) := by
  have hg : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hp : (0:ℝ) < b := by linarith
  constructor
  · refine (width_lt hb (by decide : 0 < 2)).le.trans ?_
    exact one_div_le_one_div_of_le hp (by nlinarith)
  · rw [Nat.cast_pow]
    have hw := width_gt hb 2
    unfold width scale at hw
    have hi := mul_lt_mul_of_pos_left hw hp
    rw [show (b:ℝ)*(1/b^2) = 1/b by field_simp] at hi
    linarith [mass_pos hb 2]

end
end OppositeCarries
