module
public import OppositeCarries.Catalog

@[expose] public section

namespace OppositeCarries
open Finset Filter
open scoped Classical Topology
noncomputable section

variable {b N r D i : ℕ} {a a' : Row} {rev : Bool}

lemma clean_lt (hb : 2 ≤ b) (ha : Clean b N a) (i : ℕ) : a i < b^2 := by
  have := ha.1.bound i
  have : 0 < b^2 := by positivity
  omega

def blockOf (hb : 2 ≤ b) (ha : Clean b N a) (rev : Bool) (w : Window N) : Good b :=
  let t := beginAt rev w
  let num := fun i => (⟨a i,clean_lt hb ha i⟩ : Fin (b^2))
  ⟨(num t,num (t+1),num (t+2),num (t+3)),ha.2 t (begin_range rev w).1 (begin_range rev w).2⟩

lemma block_same {hb : 2 ≤ b} {ha : Clean b N a} {ha' : Clean b N a'}
    (he : blockOf hb ha rev = blockOf hb ha' rev) (s : Slot N) :
    a (target rev s) = a' (target rev s) := by
  obtain ⟨w,j⟩ := s
  have hh := congrFun he w
  rw [target_at]
  have : j.val=0 ∨ j.val=1 ∨ j.val=2 ∨ j.val=3 := by omega
  rcases this with h|h|h|h <;> rw [h]
  · exact congrArg (fun u => u.val.1.val) hh
  · exact congrArg (fun u => u.val.2.1.val) hh
  · exact congrArg (fun u => u.val.2.2.1.val) hh
  · exact congrArg (fun u => u.val.2.2.2.val) hh

def encode (hb : 2 ≤ b) (ha : Clean b N a) (rev : Bool) (r : ℕ) : Code rev b N r :=
  (fun j => ⟨boundary rev b N a (min (position N r j) (N+1)),by
    have := boundary_le hb ha.1 (min_le_right (position N r j) (N+1)) rev
    rw [Nat.sub_add_cancel (by nlinarith : 1 ≤ b^2)] at this
    exact Nat.lt_succ_of_le this⟩,
    fun j => ⟨a j.val,clean_lt hb ha _⟩,
    fun j => ⟨a j.val/b,high_lt hb ha.1 _⟩,blockOf hb ha rev)

lemma encode_inj {hb : 2 ≤ b} (hr : 0 < r) {ha : Clean b N a} {ha' : Clean b N a'}
    (ho : ∀ i, 0 < i → i ≤ N → out rev b N a i = out rev b N a' i)
    (he : encode hb ha rev r = encode hb ha' rev r) : Before (N+1) a a' := by
  simp only [encode,Prod.mk.injEq] at he
  obtain ⟨hc,hl,hh,ht⟩ := he
  refine Recorded.injective (b:=b) (rev:=rev) (r:=r)
    ⟨⟨hb,ha.1,ha'.1,ho⟩,hr,?_,?_,?_,fun s => congrArg (· % b) (block_same ht s)⟩
  · intro i hi hcut
    obtain ⟨j,rfl⟩ := locate hcut
    have h := congrArg Fin.val (congrFun hc j)
    simpa only [EqCarry,Fin.val_mk,min_eq_left hi] using h
  · exact fun i hi => congrArg Fin.val (congrFun hl ⟨i,hi⟩)
  · intro i hi hs
    by_cases h : ∃ s : Slot N, target rev s = i
    · obtain ⟨s,rfl⟩ := h
      rw [block_same ht s]
    · have hm : i ∈ rest rev N := by
        refine mem_sdiff.mpr ⟨mem_range.mpr (by omega),?_⟩
        intro hx
        rcases mem_union.mp hx with hx|hx
        · obtain ⟨s,_,he⟩ := mem_image.mp hx
          exact hs s he.symm
        · obtain ⟨s,_,he⟩ := mem_image.mp hx
          exact h ⟨s,he⟩
      exact congrArg Fin.val (congrFun hh ⟨i,hm⟩)

lemma before_left (h : Before (N+1) a a') : leftSum b a N = leftSum b a' N :=
  sum_congr rfl fun _ hi => by rw [F_eq h (mem_range.mp hi)]

theorem fixed_cover (hb : 2 ≤ b) (hr : 0 < r) (rev : Bool) (N : ℕ) (z : Row) :
    ∃ s : Finset Row, #s ≤ countBound rev b N r ∧
      ∀ a, Valid (b^2-1) a → (∀ i, 0 < i → i ≤ N → out rev b N a i = z i) →
        ∃ u ∈ s, leftSum b u N = leftSum b a N ∧ Before (N+1) (read b u) (read b a) := by
  let P (u : Row) := ∀ i, 0 < i → i ≤ N → out rev b N u i = z i
  let Q (c : Code rev b N r) (u : Row) := ∃ hu : Clean b N u, encode hb hu rev r = c ∧ P u
  let pickRow (c : Code rev b N r) := if h : ∃ u, Q c u then Classical.choose h else fun _ => 0
  refine ⟨univ.image pickRow,card_image_le.trans ((card_univ.le).trans (code_count hb rev N r)),?_⟩
  intro a ha hz
  obtain ⟨u,hu,hl,hm⟩ := clean_exists hb ha N
  have hp : P u := by
    intro i hi hi'
    rw [← hz i hi hi']
    cases rev
    · exact hm i (by omega)
    · simp [out,hl]
  let c := encode hb hu rev r
  have hq : ∃ v, Q c v := ⟨u,hu,rfl,hp⟩
  have hv : Q c (pickRow c) := by
    rw [show pickRow c = Classical.choose hq from dite_eq_left hq]
    exact Classical.choose_spec hq
  obtain ⟨hv,he,ht⟩ := hv
  have hh := encode_inj (ha':=hu) hr (fun i hi hi' => (ht i hi hi').trans (hp i hi hi').symm) he
  exact ⟨pickRow c,mem_image_of_mem _ (mem_univ _),(before_left hh).trans hl,
    fun i hi => (hh.read_eq i hi).trans (hm i hi)⟩

end
end OppositeCarries
