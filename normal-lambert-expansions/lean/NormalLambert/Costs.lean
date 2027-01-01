module
public import NormalLambert.Concentration
public import NormalLambert.Lower
public import NormalLambert.Path
@[expose] public section
namespace NormalLambert
open LargeBases Finset Filter MeasureTheory
open scoped Classical Topology ENNReal
noncomputable section
variable {a c f g : Row} {n i j k q b m H t M : ℕ} {x z : ℝ}

def tube (b _k n l : ℕ) (p : Row) (x z : ℝ) : Set Row :=
  {c | cut n c = p ∧ |x - b*value c b - z| ≤ 2*scale b l}

lemma tube_count (hb : 2 ≤ b) (hk : 2 ≤ k) (hs : Spaced b k H) (n t : ℕ)
    (p : Row) (x z : ℝ) :
    (view k (n+(1+H)*t) (tube b k n (n+(1+H)*t) p x z)).card ≤ k^(H*t) := by
  refine short hb hk hs ?_ (fun _ ha _ hc => ha.1.trans hc.1.symm)
  rintro a ⟨_,ha⟩ c ⟨_,hc⟩
  rw [abs_le] at ha hc
  have hp := one_lt hb
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < b by linarith)
  linarith [mul_le_mul_of_nonneg_right hp.le (scale_pos hb (n+(1+H)*t)).le]

lemma estimates (hb : 2 ≤ b) (hk : 2 ≤ k) (hs : Spaced b k H)
    (U : Set Row) (s : Finset Row) (endpoints : Row → Finset ℝ)
    (hm : ∀ p ∈ s, (endpoints p).card ≤ M)
    (hu : ∀ c ∈ U, Digits k c → cut n c ∈ s ∧
      ∃ z ∈ endpoints (cut n c), |x - b*value c b - z| ≤ 2*scale b (n+(1+H)*t)) :
    (view k (n+(1+H)*t) U).card ≤ s.card * (M * k^(H*t)) := by
  refine grouped k _ U s _ (m:=n) (fun a ha hd => (hu a ha hd).1) ?_
  intro p hp
  let F := fun z => view k (n+(1+H)*t) (tube b k n (n+(1+H)*t) p x z)
  refine (card_le_card (t:=(endpoints p).biUnion F) ?_).trans (card_biUnion_le.trans ?_)
  · intro a ha
    obtain ⟨c,⟨hc,he⟩,hd,rfl⟩ := (mem_filter.mp ha).2
    obtain ⟨z,hz,h⟩ := (hu c hc hd).2
    rw [he] at hz
    exact mem_biUnion.mpr ⟨z,hz,in_view (U:=tube b k n (n+(1+H)*t) p x z) hd ⟨he,h⟩ _⟩
  · exact (sum_le_sum (s:=endpoints p) (fun z _ => tube_count hb hk hs n t p x z)).trans
      (by rw [sum_const,smul_eq_mul];exact Nat.mul_le_mul_right _ (hm p hp))

def imageRow (k : ℕ) (U : Set Row) : Set ℝ :=
  {z | ∃ c ∈ U, Digits k c ∧ code k c = z}

lemma volume_view (hk : 2 ≤ k) (n : ℕ) (U : Set Row) :
    volume (imageRow k U) ≤ ENNReal.ofReal ((view k n U).card * scale k n) := by
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast]
  refine union_bound _ (fun a => cell k a n) ?_ (fun _ _ => (cell_vol hk _ _).le)
  rintro _ ⟨c,hc,hd,rfl⟩
  exact Set.mem_biUnion (in_view hd hc n) (in_cell_of hk hd (hd.cut n) (cut_cut le_rfl c).symm)

def edges (b k : ℕ) (x : ℝ) (n : ℕ) (p : Row) : Finset ℝ :=
  ((options b k x n p) ×ˢ range b).image (fun u => pref b u.1 n + u.2*w b (n+1))

def budget (b k : ℕ) := (2*(b*k)+1)*b

def holes (b k : ℕ) (x : ℝ) (m : ℕ) (f : Row) (n : ℕ) : Set Row :=
  {c | cut m c = cut m f ∧ ∃ z ∈ edges b k x n (cut n c),
    |x - b*value c b - z| ≤ 2 * scale b (n+1)^2}

lemma cost_eq (hk : 2 ≤ k) (j m M H t : ℕ) :
    ((k^j * (M*k^(H*t)) : ℕ) : ℝ) * scale k (m+j+(1+H)*t) =
      M * scale k m * scale k t := by
  have : (0:ℝ) < k := by linarith [one_lt hk]
  unfold scale
  rw [add_mul,one_mul,pow_add,pow_add,pow_add]
  push_cast
  field_simp

lemma cost (hb : 2 ≤ b) (hk : 2 ≤ k) (hs : Spaced b k H) (x : ℝ) (f : Row)
    (hj : (1+H)*t ≤ m+j) :
    volume (imageRow k (holes b k x m f (m+j))) ≤
      ENNReal.ofReal (budget b k * scale k m * scale k t) := by
  let n := m+j
  let s := extensions k m j {cut m f}
  have hs' : s.card ≤ k^j := by simpa using ext_size (show 0 < k by omega) m j {cut m f}
  have hm (p) (_ : p ∈ s) : (edges b k x n p).card ≤ budget b k := by
    refine card_image_le.trans ?_
    rw [card_product,card_range]
    exact Nat.mul_le_mul_right _ (few_options hb hk _ _ _)
  refine (volume_view hk (n+(1+H)*t) _).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [← cost_eq hk j m (budget b k) H t]
  apply mul_le_mul_of_nonneg_right _ (scale_pos hk _).le
  apply Nat.cast_le.mpr
  refine le_trans (estimates hb hk hs _ s (edges b k x n) hm (x:=x) (n:=n) (t:=t) ?_)
    (Nat.mul_le_mul_right _ hs')
  rintro c ⟨he,z,hz,h⟩ hd
  refine ⟨mem_filter.mpr ⟨hd.mem n,?_⟩,z,hz,h.trans ?_⟩
  · rw [cut_cut (by unfold n; omega),he]
    exact mem_singleton_self _
  · rw [sq,← scale_add]
    exact mul_le_mul_of_nonneg_left (scale_anti hb (by unfold n; omega)) (by positivity)

end
end NormalLambert
