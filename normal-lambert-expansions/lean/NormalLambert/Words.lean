module
public import NormalLambert.Weight
public import Mathlib.Data.Finset.Prod

@[expose] public section
namespace NormalLambert
open LargeBases Finset
open scoped Classical
noncomputable section

abbrev Row := ℕ → ℕ
variable {a c f g : Row} {n i j k q b m : ℕ}

def cut (n : ℕ) (f : Row) : Row := fun i => if i ≤ n then f i else 0

lemma cut_le (hi : i ≤ n) : cut n f i = f i := ite_eq_left hi
lemma cut_lt (hi : n < i) : cut n f i = 0 := ite_eq_right hi.not_ge

lemma cut_eq : cut n f = cut n g ↔ ∀ i ≤ n, f i = g i := by
  constructor
  · intro h i hi
    simpa only [cut_le hi] using congrFun h i
  · intro h
    funext i
    by_cases hi : i ≤ n
    · rw [cut_le hi,cut_le hi,h i hi]
    · rw [cut_lt (by omega),cut_lt (by omega)]

lemma cut_cut (hm : m ≤ n) (f : Row) : cut m (cut n f) = cut m f :=
  cut_eq.mpr fun _ hi => cut_le (hi.trans hm)

lemma Digits.cut (hf : Digits k f) (n : ℕ) : Digits k (NormalLambert.cut n f) := by
  refine ⟨(cut_le (Nat.zero_le n)).trans hf.1,fun i => ?_⟩
  unfold NormalLambert.cut
  split
  · exact hf.2 _
  · exact hf.1 ▸ hf.2 0

lemma Digits.write (hf : Digits k f) (hi : 0 < i) (hj : j < k) :
    Digits k (Function.update f i j) := by
  refine ⟨by rw [Function.update_of_ne hi.ne]; exact hf.1, fun d => ?_⟩
  by_cases he : d = i
  · simpa [he]
  · rw [Function.update_of_ne he]
    exact hf.2 _

def words (k : ℕ) : ℕ → Finset Row
  | 0 => {fun _ => 0}
  | n+1 => ((words k n) ×ˢ (range k)).image
    (fun p => Function.update p.1 (n+1) p.2)

lemma mem_words (hk : 0 < k) : f ∈ words k n ↔ Digits k f ∧ ∀ i > n, f i = 0 := by
  induction n generalizing f with
  | zero =>
    rw [words,mem_singleton]
    refine ⟨fun h => by subst f; exact ⟨⟨rfl,fun _ => hk⟩, fun _ _ => rfl⟩,fun h => ?_⟩
    funext i
    cases i with
    | zero => exact h.1.1
    | succ i => exact h.2 _ (by omega)
  | succ n ih =>
    rw [words,mem_image]
    constructor
    · rintro ⟨⟨a,j⟩,hp,rfl⟩
      obtain ⟨ha,hj⟩ := mem_product.mp hp
      refine ⟨(ih.mp ha).1.write (by omega) (mem_range.mp hj),fun i hi => ?_⟩
      rw [Function.update_of_ne (by omega : i ≠ n+1)]
      exact (ih.mp ha).2 i (by omega)
    · rintro ⟨ha,hz⟩
      refine ⟨(cut n f,f (n+1)),mem_product.mpr ⟨ih.mpr
        ⟨ha.cut n, fun _ hi => cut_lt hi⟩, mem_range.mpr (ha.2 _)⟩,?_⟩
      funext i
      by_cases he : i = n+1
      · simp [he]
      change Function.update (cut n f) (n+1) (f (n+1)) i = _
      rw [Function.update_of_ne he]
      by_cases hi : i ≤ n
      · exact cut_le hi
      · rw [cut_lt (by omega), hz i (by omega)]

lemma Digits.mem (hf : Digits k f) (n : ℕ) : NormalLambert.cut n f ∈ words k n :=
  (mem_words (by simpa [hf.1] using hf.2 0 : 0 < k)).mpr
    ⟨hf.cut n,fun _ hi => cut_lt hi⟩

lemma cut_word (hk : 0 < k) (hf : f ∈ words k n) : cut n f = f := by
  ext i
  by_cases hi : i ≤ n
  · exact cut_le hi
  rw [cut_lt (by omega), (mem_words hk |>.mp hf).2 i (by omega)]

lemma size_words (hk : 0 < k) (n : ℕ) : (words k n).card = k^n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words,card_image_of_injOn,card_product,card_range,ih,pow_succ]
    rintro ⟨a,i⟩ ha ⟨c,j⟩ hc he
    change Function.update a (n+1) i = Function.update c (n+1) j at he
    have h : cut n a = cut n c := by
      apply cut_eq.mpr
      intro l hl
      simpa only [Function.update_of_ne (show l ≠ n+1 by omega)] using congrFun he l
    rw [cut_word hk (mem_product.mp ha).1,cut_word hk (mem_product.mp hc).1] at h
    have h' : i = j := by simpa using congrFun he (n+1)
    exact Prod.ext h h'

lemma pref_cut (b n : ℕ) (f : Row) : pref b (cut n f) n = pref b f n :=
  pref_congr (fun _ hi => cut_le hi)

lemma value_cut (hb : 2 ≤ b) (hf : Digits q f) (n : ℕ) : value (cut n f) b = pref b f n := by
  have hs := after hb (hf.cut n).2 n
  have h : value (cut n f) b - pref b (cut n f) n = 0 := by
    rw [← hs.tsum_eq]
    have ht : (fun i => (cut n f (n+(i+1)):ℝ) * w b (n+(i+1))) = fun _ => 0 := by
      funext i
      rw [cut_lt (show n < n+(i+1) by omega),Nat.cast_zero,zero_mul]
    simp only [ht,tsum_zero]
  rw [pref_cut] at h
  exact sub_eq_zero.mp h

def joinRow (b : ℕ) (a c : Row) : Row := fun i => a i + b*c i

lemma joined (ha : Digits b a) (hc : Digits k c) : Digits (b*k) (joinRow b a c) := by
  refine ⟨by simp [joinRow,ha.1,hc.1],fun i => ?_⟩
  have h := Nat.mul_le_mul_left b (show c i+1 ≤ k from hc.2 i)
  rw [Nat.mul_succ] at h
  unfold joinRow
  have := ha.2 i
  omega

lemma decompose (hb : 2 ≤ b) (hf : Digits (b*k) f) :
    ∃ a c, Digits b a ∧ Digits k c ∧ f = joinRow b a c := by
  refine ⟨fun i => f i % b, fun i => f i / b, ⟨by simp [hf.1],
    fun _ => Nat.mod_lt _ (by omega)⟩, ⟨by simp [hf.1],fun i =>
    (Nat.div_lt_iff_lt_mul (by omega : 0 < b)).mpr (by rw [mul_comm]; exact hf.2 _)⟩,?_⟩
  funext i
  exact (Nat.mod_add_div _ _).symm

lemma pref_join (b n : ℕ) (a c : Row) :
    pref b (joinRow b a c) n = pref b a n + b * pref b c n := by
  unfold pref joinRow
  rw [mul_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  push_cast
  ring

lemma value_join (hb : 2 ≤ b) (ha : Digits b a) (hc : Digits k c) :
    value (joinRow b a c) b = value a b + b * value c b := by
  apply (series hb (joined ha hc).2).unique
  refine ((series hb ha.2).add ((series hb hc.2).mul_left (b:ℝ))).congr_fun ?_
  intro i
  simp only [joinRow,Nat.cast_add,Nat.cast_mul]
  ring

end
end NormalLambert
