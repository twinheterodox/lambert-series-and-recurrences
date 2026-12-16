module

public import PrimeWords.Near
public import PrimeWords.Separate

@[expose] public section
noncomputable section
namespace PrimeWords
open Finset


variable {α : Type}

def prepend (l : List α) : (List α → ℤ) →ₗ[ℤ] (List α → ℤ) where
  toFun F v := F (l++v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def delta (t : ℕ) : List α → ((List α → ℤ) →ₗ[ℤ] ℤ)
  | [] => LinearMap.proj []
  | a::u => (delta t u).comp (prepend (List.replicate t a) - LinearMap.id)

theorem delta_cons (t : ℕ) (u : List α) (a : α) (F : List α → ℤ) :
    delta t (a::u) F =
      delta t u (fun v => F (List.replicate t a ++ v) - F v) := by
  rw [delta]
  rfl

theorem delta_near {t B : ℕ} (u : List α) {F : List α → ℤ} {E : ℝ}
    (h : ∀ v : List α, v.length ≤ u.length*t → Near B E (F v)) :
    Near B (2^u.length*E) (delta t u F) := by
  induction u generalizing E F with
  | nil => simpa [delta] using h [] (by simp)
  | cons a u ih =>
    rw [delta_cons,List.length_cons,pow_succ,mul_assoc]
    apply ih
    intro v hv
    simp only [List.length_cons,Nat.succ_mul] at h
    exact Near.sub (h _ (by simp;omega)) (h v (by omega))

variable [DecidableEq α]

def feature (w v : List α) : ℤ := hits v w

theorem feature_step (a b : α) (w l : List α) :
    prepend (a::l) (feature (b::w)) =
      prepend l (feature (b::w)) + if a=b then prepend l (feature w) else 0 := by
  ext v
  by_cases h : a=b <;> simp [prepend,feature,hits,h]

theorem delta_feature (t : ℕ) (u x : List α) (hx : x.length ≤ u.length) :
    delta t u (feature x) = if u=x then (t:ℤ)^u.length else 0 := by
  induction u generalizing x with
  | nil =>
    simp only [List.length_nil,nonpos_iff_eq_zero,List.length_eq_zero_iff] at hx
    subst x
    change feature [] [] = _
    simp [feature,hits]
  | cons a u ih =>
    have pref (l w : List α) (hw : w.length ≤ u.length) :
        delta t u (prepend l (feature w)) = if u=w then (t:ℤ)^u.length else 0 := by
      induction l generalizing w with
      | nil => exact ih w hw
      | cons b l il =>
        cases w with
        | nil =>
          have he : prepend (b::l) (feature ([] : List α)) = feature [] := by
            ext; simp [prepend,feature,hits]
          rw [he]
          exact ih _ hw
        | cons c w =>
          have hw' : w.length < u.length := hw
          have hn : u ≠ w := fun h => by subst u;omega
          rw [feature_step,map_add,il _ hw]
          split_ifs <;> simp [il w hw'.le,hn]
    rw [delta_cons]
    cases x with
    | nil =>
      have hh : (fun v => feature ([] : List α) (List.replicate t a ++ v) - feature [] v) = 0 := by
        ext; simp [feature,hits]
      simp [hh]
    | cons b x =>
      have he : x.length ≤ u.length := Nat.le_of_succ_le_succ hx
      have ht (k : ℕ) :
          delta t u (prepend (List.replicate k a) (feature (b::x)) - feature (b::x)) =
            if a=b ∧ u=x then (k:ℤ)*t^u.length else 0 := by
        induction k with
        | zero =>
          change delta t u (feature (b::x) - feature (b::x)) = _
          simp
        | succ k hk =>
          rw [List.replicate_succ,feature_step,add_sub_right_comm,map_add,hk]
          by_cases e : a=b
          · rw [ite_eq_left e,pref _ x he]
            by_cases ex : u=x <;> simp [e,ex,add_mul]
          · simp [e]
      change delta t u (prepend (List.replicate t a) (feature (b::x)) - feature (b::x)) = _
      rw [ht,List.length_cons,pow_succ']
      simp


variable {w : Weights α} {d : ℕ}

theorem Weights.poly_nil (hw : ∀ x ∈ w.I, x ≠ []) : w.poly [] = 0 := by
  apply sum_eq_zero
  intro x hx
  cases x with
  | nil => exact (hw [] hx rfl).elim
  | cons a x => simp [hits]

theorem Weights.extract (t : ℕ) (u : List α) (hu : u ∈ w.I) (h : w.degree u.length) :
    delta t u w.poly = w.c u*(t:ℤ)^u.length := by
  have he : w.poly = ∑ x ∈ w.I, w.c x • feature x := by
    ext v
    simp [Finset.sum_apply,poly,feature]
  rw [he,map_sum,sum_eq_single_of_mem u hu]
  · rw [map_smul,delta_feature t u u le_rfl];simp
  · intro x hx hn
    rw [map_smul,delta_feature t u x (h _ hx)];simp [Ne.symm hn]

theorem Weights.eliminate [Finite α] {χ : ℕ → Option α} {f : ℕ → ℤ}
    {R C b : ℕ} (hb : 2 ≤ b) (hc : Rich χ) (hf : Sparse f R C)
    (hw : ∀ x ∈ w.I, x ≠ []) (hn : ∀ x ∈ w.I, w.c x ≠ 0)
    (ha : AllWhole b (w.digit χ f)) : w.I = ∅ := by
  by_contra hne
  obtain ⟨u,hu,hm⟩ := exists_max_image w.I List.length (nonempty_iff_ne_empty.mpr hne)
  have hd : 0 < u.length := List.length_pos_iff.mpr (hw _ hu)
  have hh : w.degree u.length := hm
  obtain ⟨z,hz⟩ := threshold (a:=w.c u) hb
  obtain ⟨t,N,E,ht,he,hs⟩ := hh.uniform hd hb hc hf ha z
  have ht' : Near (b^(4*z+1)*t^u.length) (2^u.length*E) (delta t u w.poly) := by
    apply delta_near
    intro v hv
    obtain ⟨P,hP,hc',hp,hf'⟩ := hf.spell hc N v
    have ho := hs P hP (hc'.trans (hv.trans (Nat.mul_le_mul_right t (Nat.le_add_right ..))))
    have h1 : word χ (1:ℕ).primeFactors = [] := by simp [word]
    simpa only [digit,hp,hf',h1,hf.unit,poly_nil hw,add_zero,sub_zero] using ho
  rw [extract t u hu hh,← Nat.cast_pow] at ht'
  exact ht'.impossible (by simpa only [Nat.cast_pow] using he) (pow_pos ht _) (hn _ hu) hz

end PrimeWords
