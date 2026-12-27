module
public import Subsum.Reading

@[expose] public section

noncomputable section
namespace Subsum
open Finset

variable {m X v s : ℕ} {A : Finset ℕ}

theorem truncated (ha : ∀ d ∈ A, m < d) (hx : #A ≤ X) (hs : s < v) :
    ∃ r : ℕ, |2^(v-1)*amount A - r - mainPart A v s - extra A m v s| ≤ X * u (s+1) := by
  obtain ⟨r,hr⟩ := read_sum (fun d hd => (Nat.zero_le m).trans_lt (ha d hd)) (v-1)
  have ht := (hasSum_nat_add_iff' (s+1)).mpr hr
  have hp : ∀ j, 0 ≤ Stream A (v-1) (j+(s+1)) :=
    fun _ => mul_nonneg (Nat.cast_nonneg _) (up _).le
  have hf : ∑ j ∈ range (s+1), Stream A (v-1) j = mainPart A v s + extra A m v s := by
    rw [mainPart,extra,← sum_add_distrib]
    refine sum_congr rfl fun j hj => ?_
    have := mem_range.mp hj
    rw [Stream,show v-1+(j+1)=v+j by omega,splitHits ha (by omega),add_mul]
  refine ⟨r,?_⟩
  have hn : 0 ≤ 2^(v-1)*amount A - r - ∑ j ∈ range (s+1), Stream A (v-1) j := ht.tsum_eq ▸ tsum_nonneg hp
  rw [sub_sub,← hf,abs_of_nonneg hn]
  refine hasSum_le ?_ ht ((usum (s+1)).mul_left (X:ℝ))
  intro j
  rw [show j+(s+1)+1=s+1+1+j by omega]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr ((card_filter_le _ _).trans hx)) (up _).le

inductive Reach (m : ℕ) : ℕ → ℕ → ℕ → Prop where
| root (v s : ℕ) : Reach m v s v
| via {v i j s t : ℕ} : j ≤ s → i ∈ kids m v j → Reach m i (s-j) t → Reach m v s t

variable {t : ℕ}
theorem Reach.bounds (h : Reach m v s t) (hv : m < v) : m < t ∧ t ≤ v := by
  induction h with
  | root => exact ⟨hv,le_rfl⟩
  | via _ hi _ ih =>
    obtain ⟨he,hl,_⟩ := child hi
    exact ⟨(ih he).1,(ih he).2.trans hl.le⟩

theorem Reach.extend (h : Reach m v s t) {r : ℕ} (hs : s ≤ r) : Reach m v r t := by
  induction h generalizing r with
  | root => exact .root _ _
  | via hj hi _ ih => exact .via (hj.trans hs) hi (ih (Nat.sub_le_sub_right hs _))

theorem Reach.separation (h : Reach m v s t) (ht : t < v) : 2*t ≤ v+s := by
  cases h with
  | root => omega
  | via hj hi h =>
    obtain ⟨he,_,d,hd,heq⟩ := child hi
    have := (h.bounds he).2
    have := Nat.mul_le_mul this hd
    omega

end Subsum
