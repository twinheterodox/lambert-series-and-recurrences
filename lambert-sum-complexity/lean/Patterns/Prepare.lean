module
public import Patterns.ScaleSpace

@[expose] public section

noncomputable section
namespace Patterns
open Filter Topology Finset

/- Affine positions adapted from Hong's Sample257,
   https://doi.org/10.5281/zenodo.25645461 (CC BY 4.0). -/
namespace Signal
open E257 Sieve Pool Real
open scoped Classical
variable {A : Set ℕ} {a b n t D Z k P H L K : ℕ}
open CRT Prism
variable {s l M W₀ r₀ X j y Q : ℕ}
variable {B : Bundle K H s l M Z W₀ r₀ (s/2)} {σ : B.Idx → Bool}
variable {g : Game A a t L X B σ} {z : ℕ} {T : ℝ}

lemma bulk_mono {E F : Finset ℕ} (he : E ⊆ F) : bulk E ∣ bulk F :=
  prod_dvd_prod_of_subset _ _ _ he

lemma prepare (g : Game A a t L X B σ) (h : Space g T) : Nonempty (Trial g T) := by
  have hx := h.large
  have hx0 := (exp_pos T).le
  have ht := h.high
  have hH : 1 ≤ H := by have := g.low; have := g.high; omega
  have hd (i : B.Idx) : (bulk (B.path i):ℝ) ≤ √(exp T)/2 := by
    have he := (Nat.cast_le (α:=ℝ)).mpr (Nat.le_of_dvd B.modpos (B.line i).dvd)
    linarith [h.modulus]
  obtain ⟨w,n,ha,hx',hn,hmax⟩ := CRT.progression (exp_pos T)
    (one_le_exp (by linarith : 0 ≤ 98*T/100)) g.pos h.width g.r
  have hroot : 2*√(exp T) ≤ exp T := by nlinarith [sq_sqrt hx0]
  choose b hb hbi hbx using fun i : B.Idx => signed_shift (hroot.trans_lt hx')
    ((hd i).trans (half_le_self (sqrt_nonneg _)))
    ((Nat.cast_le.mpr (below B.h i le_rfl hH)).trans h.shifts)
    (B.line i).affine
  let f (i : B.Idx) (j : ℕ) := b i+bulk (B.path i)*j
  let startAt (i : B.Idx) (z : ℕ) := val (b i) g.W z / bulk (B.path i)
  have hres (i : B.Idx) (j z : ℕ) : At (g.r) g.W (val (f i j) g.W z) (B.h i j) := by
    have h1 : w + g.W*z ≡ g.r [MOD g.W] := by
      simpa only [add_zero] using ha.add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right g.W z))
    have h2 := (Int.natCast_modEq_iff.mpr h1).add (Int.ModEq.refl (B.h i j))
    unfold At
    refine Int.ModEq.trans ?_ h2
    apply congrArg (fun x : ℤ => x % (g.W:ℤ))
    unfold f Sieve.val
    push_cast
    rw [hbi,(B.line i).affine j]
    ring
  have heq (i : B.Idx) (j z : ℕ) : val (f i j) g.W z = bulk (B.path i)*(startAt i z+j) := by
    obtain ⟨_,E,hs,_,_,hE,_⟩ := g.facts le_rfl hH (hres i 1 z)
    have h1 : bulk (B.path i) ∣ Nat.gcd (val (f i 1) g.W z) g.W := by
      rw [hE]; exact (bulk_mono hs).trans ((dvd_mul_left _ _).trans (dvd_mul_right _ _))
    have h2 := h1.trans (Nat.gcd_dvd_left _ _)
    have h3 (l : ℕ) : val (f i l) g.W z = val (b i) g.W z + bulk (B.path i)*l := by
      unfold f Sieve.val; omega
    rw [h3] at h2
    have h4 := (Nat.dvd_add_left (dvd_mul_right _ _)).mp h2
    rw [h3,mul_add]
    unfold startAt
    rw [Nat.mul_div_cancel' h4]
  have hs : Fintype.card (B.Idx ⊕ B.Idx) = rows B := by rw [Fintype.card_sum,rows,two_mul]
  obtain ⟨S,hc⟩ := make_many h.high (positive B) hs (w:=fun _ => g.W) (fun _ => g.pos)
    h.room hn (forms f L)
  have hsmall (i : B.Idx) (z) (hz : z ∈ S) :
      (val (b i) g.W z:ℝ) ≤ 2*(exp T) + √(exp T) := by
    have h1 := hmax z (mem_range.mp (hc.sub hz))
    unfold Sieve.val
    push_cast at h1 ⊢
    linarith [hbx i]
  have hall (i : B.Idx) (j : ℕ) : (f i j : ℤ) = w + B.h i j := by
    unfold f; push_cast; rw [hbi,(B.line i).affine j]; ring
  refine ⟨n,f,startAt,S,hc,hres,heq,?_,?_,?_⟩
  · intro i i' j he
    apply Int.ofNat_inj.mp
    rw [hall,hall,he]
  · intro i j _ hj z hz
    have h1 : val (f i j) g.W z = val (b i) g.W z + bulk (B.path i)*j := by
      unfold f Sieve.val; omega
    rw [h1,Nat.cast_add,Nat.cast_mul]
    refine ⟨by unfold Sieve.val; have := hb i; omega,?_⟩
    have h2 := mul_le_mul (hd i) hj (Nat.cast_nonneg _) (by positivity)
    linarith [sq_sqrt hx0,hsmall i z hz]
  · intro i z hz
    exact (Nat.cast_le.mpr (Nat.div_le_self _ _)).trans (by linarith [hsmall i z hz])

end Signal

end Patterns
