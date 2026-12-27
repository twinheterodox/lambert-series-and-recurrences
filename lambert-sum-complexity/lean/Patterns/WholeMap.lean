module
public import Patterns.DivisorBlocks
public import Patterns.DivisorMatrix
public import Patterns.PolynomialCount

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

namespace Rigidity
open E257 Signal Prism Words MvPolynomial
open scoped Classical
variable {σ ι τ : Type} {a b k s r t n d m Z : ℕ}
variable [Fintype ι]
variable {p : ι → Finset ℕ} {H : ℕ} {A : Set ℕ} {U V : Finset ℕ}

def Missing (A : Set ℕ) (Z k m n : ℕ) :=
  ∀ a ∈ Icc 1 (top k), ∀ r t : Fin (k+1), ¬ Example A Z k a r t m n

abbrev Vars (p : ι → Finset ℕ) (H a k m n : ℕ) :=
  Block a k × fields p H m n

def output (p : ι → Finset ℕ) (H a k m n : ℕ) (i : ι) : MvPolynomial (Vars p H a k m n) ℂ :=
  ∑ j : Block a k, formula p H m n (Prod.mk j) i

lemma encode (h : Missing A Z k m n) (hz : top k ≤ Z) (e : Packet a k s p)
    {v : ι → ℕ} (hv : Readable A Z a k p v) (H : ℕ) :
    ∃ x, ∀ i, eval x (output p H a k m n i) = (v i:ℂ) := by
  obtain ⟨R,hr,hk,_,he⟩ := hv.witness
  let U := low H R
  let V := high H R
  have hr' : primes Z (U ∪ V) := by rwa [show U ∪ V = R from partition _ _]
  have hd : Disjoint U V := apart _ _
  have hm (j : Block a k) :
      ¬ Resistant (table A j.1.val U V j.2.1 j.2.2) m n := by
    obtain ⟨hdv,_⟩ := Nat.mem_divisors.mp j.1.property
    have hpos := Nat.pos_of_mem_divisors j.1.property
    apply mt (make_example hpos hr' hd _) (h _ (mem_Icc.mpr
      ⟨hpos,(Nat.le_of_dvd e.pos hdv).trans e.le⟩) _ _)
    rw [show U ∪ V = R from partition _ _]
    exact (Nat.add_le_add_left (Ω_mono hdv e.pos) _).trans hk
  have hx (j : Block a k) := represent p (H:=H) (fun _ h => (mem_filter.mp h).2)
    (fun _ h => (mem_filter.mp h).2) (hm j)
  choose y hy using hx
  let x (z : Vars p H a k m n) := y z.1 z.2
  refine ⟨x,fun i => ?_⟩
  have hu : U.card ≤ k := (card_filter_le _ _).trans (by omega : R.card ≤ k)
  have ht : V.card ≤ k := (card_filter_le _ _).trans (by omega : R.card ≤ k)
  have he' := readings e.pos (e.le.trans hz) hr' hu ht hd A (p i)
  rw [show U ∪ V = R from partition _ _] at he'
  rw [he,he',output,map_sum]
  exact sum_congr rfl fun j _ => hy j (Prod.mk j) x (fun _ => rfl) i

variable [Nonempty ι]

lemma image_bound (h : Missing A Z k m n) (hz : top k ≤ Z) (e : Packet a k s p)
    {G : Finset (ι → ℕ)} (hg : ∀ v ∈ G, Readable A Z a k p v) (hl : (labels p).card ≤ k) (H : ℕ) :
    G.card ≤ (2^k*((2^k+1)*(k+2))+1)^Fintype.card (Vars p H a k m n) := by
  let I := (labels p).powerset.image (Function.invFun p)
  have hI : I.card ≤ 2^k := card_image_le.trans ((card_powerset _).trans_le
    (Nat.pow_le_pow_right (by decide) hl))
  refine (polynomial_count (d:=k+2) (n:=2^k) I G ?_ ?_ (output p H a k m n)
    (fun _ => sum_degree fun _ _ => formula_degree hl _ _ _ _ _)
    (fun v hv => encode h hz e (hg v hv) H)).trans ?_
  · intro v hv w hw he
    obtain ⟨R,_,_,_,hr⟩ := (hg v hv).witness
    obtain ⟨S,_,_,_,hs⟩ := (hg w hw).witness
    ext i
    have ht := he _ (mem_image_of_mem (Function.invFun p) (mem_powerset.mpr (labels_sub p i)))
    rwa [hr,hs,(show p (Function.invFun p (p i)) = p i from Function.invFun_eq (f:=p) ⟨i,rfl⟩),← hr,← hs] at ht
  · intro v hv i
    obtain ⟨R,hr,hk,_,he⟩ := (hg v hv).witness
    rw [he]
    exact weight_bound e.pos hr hk _ _
  · gcongr

end Rigidity

end Patterns
