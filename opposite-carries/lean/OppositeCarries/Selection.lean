module
public import OppositeCarries.Endpoints

@[expose] public section

namespace OppositeCarries
open Finset Filter
open scoped Classical Topology
noncomputable section

variable {b D n k d : ℕ} {a a' e e' : Row} {x : ℝ}

lemma slack (hb : 2 ≤ b) (hn : 3 ≤ n) :
    b * w b n + ((b:ℝ)+1)*w b (n+1) < (b:ℝ)^2 * mass b n := by
  have hg : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hp : (0:ℝ) < b := by linarith
  have ht := width_gt hb n
  unfold width at ht
  have hw := w_lt hb (by omega : 0 < n) (by decide : 0 < 1)
  rw [pow_one,← mul_div_assoc,mul_one] at hw
  have hm : ((b:ℝ)^3-1)*w b n ≤ (b:ℝ)^3 * scale b n := by
    have hd := denom hb (by omega : n ≠ 0)
    unfold w scale
    field_simp
    linarith [pow_le_pow_right₀ (one_lt hb).le hn]
  have h := mul_lt_mul_of_pos_left ((lt_div_iff₀ hp).mp hw)
    (show 0 < ((b:ℝ)+1)*(b-1) by nlinarith)
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ (b:ℝ)*(b-1) by nlinarith)
  linarith only [hm,h,mul_lt_mul_of_pos_left ht (show 0 < (b:ℝ)^3 by positivity)]

lemma spacing (hb : 2 ≤ b) (hn : 3 ≤ n) (hD : b^2+b ≤ D+1) :
    b * w b n + ((b:ℝ)-1)*mass b n ≤ ((D:ℝ)+1-b)*mass b n := by
  have hg : (2:ℝ) ≤ b := by exact_mod_cast hb
  have hp : (0:ℝ) < b := by linarith
  have hd : (b:ℝ)^2+b ≤ (D:ℝ)+1 := by exact_mod_cast hD
  have ht := width_gt hb n
  unfold width at ht
  have hm : ((b:ℝ)^2-b)*w b n ≤ ((b:ℝ)^2-b+1)*scale b n := by
    have hr := denom hb (by omega : n ≠ 0)
    unfold w scale
    field_simp
    have hi := pow_le_pow_right₀ (one_lt hb).le (show 2 ≤ n by omega)
    linarith
  have hh := mul_lt_mul_of_pos_left ht (show 0 < (b:ℝ)^2-b+1 by nlinarith)
  have hw := mul_le_mul_of_nonneg_right hd (mass_pos hb n).le
  apply le_of_mul_le_mul_left _ (show 0 < (b:ℝ)-1 by linarith)
  linarith only [hm,hh,mul_le_mul_of_nonneg_right hw (show 0 ≤ (b:ℝ)-1 by linarith)]

def nextDigit (b : ℕ) (e a : Row) (n d : ℕ) :=
  pick b 0 (proper a (n+1) + (incoming b a n + d) / b) (e (n+1))

lemma next_actual (hn : 0 < n) :
    nextDigit b e a n (a n) = pick b 0 (incoming b a (n+1)) (e (n+1)) := by
  rw [nextDigit,incoming,incoming,carry,split_F _ hn,add_assoc (a n),add_comm (a n)]

def cost (b k : ℕ) (e a : Row) (n d : ℕ) : ℝ :=
  cut b a n + d * w b n +
  if k = 0 then ((b:ℝ)-1)*mass b n else ((nextDigit b e a n d:ℝ)+1)*w b (n+1)

def choices (b D k : ℕ) (x : ℝ) (e a : Row) (n : ℕ) :=
  (range (D+1)).filter fun d =>
    (incoming b a n+d)%b = e n ∧ (d < b ∨ cost b k e a n d ≤ x)

def select (b D k : ℕ) (x : ℝ) (e : Row) (n : ℕ) (a : Row) : ℕ :=
  if 3 ≤ n then (choices b D k x e a n).sup id else 0

def rule (b D k : ℕ) (x : ℝ) (e : Row) := gen (select b D k x e)

lemma select_congr (ha : Before n a a') (he : Before (n+k+1) e e') :
    select b D k x e n a = select b D k x e' n a' := by
  by_cases hn : 3 ≤ n
  · have hc (d : ℕ) : cost b k e a n d = cost b k e' a' n d := by
      unfold cost
      rw [cut_congr ha (by omega)]
      split
      · rfl
      · rw [nextDigit,nextDigit,proper_next (by omega) ha,incoming_eq ha,he (n+1) (by omega)]
    have h : choices b D k x e a n = choices b D k x e' a' n := by
      ext d
      simp only [choices,mem_filter,incoming_eq (b:=b) ha,he n (by omega),hc]
    rw [select,select,h]
  · simp [select,hn]

lemma rule_eq (b D k : ℕ) (x : ℝ) (e : Row) (n : ℕ) :
    rule b D k x e n = select b D k x e n (rule b D k x e) :=
  gen_eq (f:=select b D k x e) (fun _ _ _ ha => select_congr ha (fun _ _ => rfl)) n

lemma rule_causal (he : Before (n+k+1) e e') : rule b D k x e n = rule b D k x e' n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [rule_eq,rule_eq b D k x e']
    apply select_congr _ he
    exact fun i hi => ih i hi (he.mono (by omega))

lemma rule_spec (hb : 2 ≤ b) (hD : b ≤ D+1) (he : Message b e) (hn : 3 ≤ n)
    (ha : a n = select b D k x e n a) :
    a n ≤ D ∧ (incoming b a n+a n)%b = e n ∧ (a n < b ∨ cost b k e a n (a n) ≤ x) ∧
      (a n + b ≤ D → x < cost b k e a n (a n + b)) := by
  let s := choices b D k x e a n
  have hs : s.Nonempty := by
    let d := pick b 0 (incoming b a n) (e n)
    have hd : d < b := by simpa [d] using (pick_range hb 0 (incoming b a n) (e n)).2
    exact ⟨d,mem_filter.mpr ⟨mem_range.mpr (by omega),pick_ok hb (he.lt hb n) _ _,Or.inl hd⟩⟩
  rw [select,ite_eq_left hn] at ha
  have hm : a n ∈ s := by
    rw [ha]
    obtain ⟨i,hi,hh⟩ := exists_mem_eq_sup s hs id
    rw [hh]
    exact hi
  obtain ⟨hd,hr,hc⟩ := mem_filter.mp hm
  refine ⟨Nat.le_of_lt_succ (mem_range.mp hd),hr,hc,?_⟩
  intro h
  by_contra! hh
  have hi : a n + b ∈ s := by
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),?_,Or.inr hh⟩
    rw [← add_assoc,Nat.add_mod_right,hr]
  have hh' : a n + b ≤ s.sup id := le_sup (f:=id) hi
  change a n = s.sup id at ha
  omega

lemma rule_fits (hb : 2 ≤ b) (hD : b ≤ D+1) (he : Message b e) (n : ℕ) :
    Fits b D e n (rule b D k x e) := by
  have hs (i : ℕ) (hi : i < 3) : rule b D k x e i = 0 := by
    rw [rule_eq,select,ite_eq_right (by omega)]
  rcases le_or_gt 3 n with hn|hn
  · induction n,hn using Nat.le_induction with
    | base => exact fits_three he hs D
    | succ n hn ih =>
      obtain ⟨hd,hr,_⟩ := rule_spec hb hD he hn (rule_eq b D k x e n)
      exact ih.push hn hd hr
  · have h := fits_three he hs D
    exact ⟨hs,fun i hi => h.bounded i (by omega),h.matched.mono hn.le⟩

end
end OppositeCarries
