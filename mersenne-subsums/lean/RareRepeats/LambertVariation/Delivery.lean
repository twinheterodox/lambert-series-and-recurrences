module

public import RareRepeats.LambertVariation.Single

@[expose] public section
noncomputable section
namespace LambertVariation.Cube
open Finset Real Filter
open scoped Classical

open Sieve

open Congruence
open Regime
variable {a K H b d t i j n r v : ℕ} {f : ℕ → ℤ}

def plain : Regime where
  U := pure 0
  low _ := 0
  room _ _ _ := True
  down := fun _ _ => trivial
  add := fun _ _ => trivial
  scale := fun _ _ _ x => Eventually.of_forall fun _ =>
    ⟨max x 0,le_max_left _ _,div_nonneg (le_max_right _ _) (sq_nonneg _),fun _ _ => trivial⟩

def margin (N H : ℕ) : ℝ := 1 / ((N:ℝ)*H)^2

theorem margin_pos (hN : 0 < n) (hH : 0 < H) : 0 < margin n H := by
  unfold margin
  positivity

theorem budget {c : ℝ} (hc : 0 < c) (N D : ℕ) :
    ∀ᶠ t : ℝ in atTop, N*((D:ℝ)*(5*exp (-(c*t)))) ≤ 1/8 := by
  filter_upwards [shrink hc (40*N*D)] with t ht
  rw [exp_neg]
  field_simp
  linarith

variable {A : Sequence 2 f} {S : Source plain f} {C : Supply S 2 d}
  {U : Setup S.a (8*d) H} {E : Finset ℕ} {B : ℝ → ℕ → Prop}

theorem delivery (s : Setting A C 1 H)
    (hE : ∀ z, plain.ready i C.k E z → ¬ S.stop 2 C.t d z)
    (hs : Suitable E 0 v) (hv : S.reach 2 C.t d v)
    (hV : Far (wheel S.a 1 (8*d+1) H+H) v)
    (hu : U.train.size.Coprime v) (hB : Thin B) (bit : Prop) :
    ∃ τ : ℝ, ∃ n : ℕ, Report A d bit n ∧ ¬B τ n ∧
      ∀ j ∈ Icc 1 (8*d), ∃ w : ℕ, 0 < w ∧
        (∀ p : ℕ, Nat.Prime p → p ∣ w → margin 1 H*τ < log p) ∧
        (U.hub.h j).Coprime (U.train.m j) ∧ w.Coprime (U.hub.h j * U.train.m j) ∧
        n+j = w*(U.hub.h j * U.train.m j) := by
  let u := if bit then v else 1
  have hp : 0 < u := by unfold u;split;exact Nat.zero_lt_of_lt hs.1;exact Nat.one_pos
  have lv : Far (wheel S.a 1 (8*d+1) H+H) u := by
    unfold u
    split
    · exact hV
    · exact fun _ hp hd => (hp.not_dvd_one hd).elim
  have cv : u.divisors.card ≤ 2^C.t := by
    unfold u
    split
    · exact hv.1
    · simp;exact Nat.one_le_pow _ _ (by decide)
  let V := U.signal hp (lv.mono (Nat.le_add_left H _)) cv
  have ht : U.train.size.Coprime u := by unfold u;split;exact hu;exact Nat.coprime_one_right _
  have hf : U.grid.fits V := U.fits (lv.unit (wheel_pos _ _ _ _) (Nat.le_add_right _ _)) ht
  obtain ⟨r,hr⟩ := U.grid.place V hf
  have hh := s.high
  obtain ⟨τ,h1,h2,h3,h4,h5⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((shrink (by norm_num : (0:ℝ) < 65536) H).and
      ((shrink (by norm_num : (0:ℝ) < 1) (U.grid.W V)).and
        ((budget (margin_pos Nat.one_pos (show 0 < H by omega)) 1 E.card).and
          (hB (U.grid.W V) (1/8) (by norm_num)))))).exists
  let J : Frame U.grid V :=
    ⟨τ,h1,hf,by simpa using h3,by exact_mod_cast h2.trans (length_lb τ),
     fun _ _ => Nat.zero_le _⟩
  have he : J.cut = margin 1 H*τ := by
    change τ/((1:ℕ)*(H:ℝ))^2 = _
    unfold margin
    ring
  obtain ⟨n,hn,hb⟩ := J.choose hr E (by rw [he];exact h4) (h5 (J.draw r) rfl rfl le_rfl)
  have hd := J.decode s hr U.mem hn hE (by
    rw [he]
    have := margin_pos Nat.one_pos (show 0 < H by omega)
    change 0 ≤ _
    positivity) (fun _ _ => trivial) hs hv (bit:=bit) rfl
  have h0 : (J.Y U.mem).m n = n := by simp [Row.m,Frame.Y,Setup.grid,oneRow]
  rw [h0] at hd
  refine ⟨τ,n,hd,hb,fun j hj => ?_⟩
  rw [← he]
  exact U.factors J hr hj hn.picked

end LambertVariation.Cube
