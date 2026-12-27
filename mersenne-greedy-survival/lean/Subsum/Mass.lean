module
public import Subsum.Smooth

@[expose] public section

noncomputable section
namespace Subsum
open Finset

abbrev MatrixN := ℕ → ℕ → ℝ

def total (K : MatrixN) (T : Finset ℕ) (F : ℕ → ℝ) (v : ℕ) :=
  ∑ t ∈ T, K v t * F t

structure Mass (F : ℕ → ℝ) (A : ℝ) : Prop where
  nn : ∀ t, 0 ≤ F t
  pos : 0 ≤ A
  sum : ∀ V : ℕ, ∑ v ∈ Icc 1 V, F v ≤ A * V

structure Control (K : MatrixN) (C : ℝ) : Prop where
  nn : ∀ v t, 0 ≤ K v t
  pos : 0 ≤ C
  bound : ∀ {F A}, Mass F A → ∀ T, Mass (total K T F) (C*A)

variable {K H : MatrixN} {C D A B : ℝ} {F G : ℕ → ℝ}

theorem Mass.mono (h : Mass F A) (hn : ∀ i, 0 ≤ G i) (hg : ∀ i, G i ≤ F i)
    (hab : A ≤ B) : Mass G B :=
  ⟨hn,h.pos.trans hab,fun V => (sum_le_sum fun v _ => hg v).trans
    ((h.sum V).trans (mul_le_mul_of_nonneg_right hab (by positivity)))⟩

theorem Control.increase (h : Control K C) (hc : C ≤ D) : Control K D :=
  ⟨h.nn,h.pos.trans hc,fun hf T => (h.bound hf T).mono (h.bound hf T).nn
    (fun _ => le_rfl) (mul_le_mul_of_nonneg_right hc hf.pos)⟩

theorem Control.add (h : Control K C) (k : Control H D) :
    Control (fun v t => K v t + H v t) (C+D) := by
  refine ⟨fun v t => add_nonneg (h.nn ..) (k.nn ..),add_nonneg h.pos k.pos,?_⟩
  intro F A hf T
  refine ⟨fun v => sum_nonneg fun t _ => mul_nonneg (add_nonneg (h.nn ..) (k.nn ..))
    (hf.nn _),mul_nonneg (add_nonneg h.pos k.pos) hf.pos,fun V => ?_⟩
  simp only [total,add_mul,sum_add_distrib]
  exact add_le_add ((h.bound hf T).sum V) ((k.bound hf T).sum V)

def diag : MatrixN := fun v t => if t = v then 1 else 0

theorem ctrl_diag : Control diag 1 := by
  refine ⟨fun v t => by unfold diag; split <;> norm_num,zero_le_one,?_⟩
  intro F A hf T
  rw [one_mul]
  have he (v : ℕ) : total diag T F v = if v ∈ T then F v else 0 := by
    simp [total,diag,ite_mul]
  refine hf.mono (fun i => ?_) (fun i => ?_) le_rfl <;>
    rw [he] <;> split <;> first | exact hf.nn i | exact le_rfl

def blend (S : Finset ℕ) (w : ℕ → ℝ) (K : ℕ → MatrixN) : MatrixN :=
  fun v t => ∑ i ∈ S, w i * K i v t

theorem ctrl_blend {S : Finset ℕ} {w c : ℕ → ℝ} {K : ℕ → MatrixN}
    (hw : ∀ i ∈ S, 0 ≤ w i) (hk : ∀ i ∈ S, Control (K i) (c i)) :
    Control (blend S w K) (∑ i ∈ S, w i * c i) := by
  have hn (v t) : 0 ≤ blend S w K v t :=
    sum_nonneg fun i hi => mul_nonneg (hw _ hi) ((hk _ hi).nn ..)
  have hp : 0 ≤ ∑ i ∈ S, w i*c i :=
    sum_nonneg fun i hi => mul_nonneg (hw _ hi) (hk _ hi).pos
  refine ⟨hn,hp,?_⟩
  intro F A hf T
  refine ⟨fun v => sum_nonneg fun t _ => mul_nonneg (hn ..) (hf.nn _),mul_nonneg hp hf.pos,
    fun V => ?_⟩
  have he (v : ℕ) : total (blend S w K) T F v =
      ∑ i ∈ S, w i * total (K i) T F v := by
    simp only [total,blend,sum_mul,mul_sum,mul_assoc]
    rw [sum_comm]
  simp_rw [he]
  rw [sum_comm,sum_mul,sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [← mul_sum,mul_assoc,mul_assoc,← mul_assoc (c i) A]
  exact mul_le_mul_of_nonneg_left (((hk _ hi).bound hf T).sum V) (hw _ hi)

theorem ctrl_mix {S : Finset ℕ} {w : ℕ → ℝ} {K : ℕ → MatrixN}
    (hw : ∀ i ∈ S, 0 ≤ w i) (hk : ∀ i ∈ S, Control (K i) C)
    (hc : 0 ≤ C) (hd : ∑ i ∈ S, w i ≤ D) : Control (blend S w K) (D*C) :=
  (ctrl_blend (c:=fun _ => C) hw hk).increase (by
    rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hd hc)

theorem lower_blend {S : Finset ℕ} {w : ℕ → ℝ} {K : ℕ → MatrixN}
    (hw : ∀ i ∈ S, 0 ≤ w i) (hk : ∀ i ∈ S, ∀ v t, 0 ≤ K i v t)
    {i : ℕ} (hi : i ∈ S) (v t : ℕ) : w i * K i v t ≤ blend S w K v t :=
  single_le_sum (f:=fun i => w i*K i v t) (fun i h => mul_nonneg (hw i h) (hk i h v t)) hi

end Subsum
