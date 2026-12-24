module

public import RareRepeats.LambertVariation.Obstruction

@[expose] public section
noncomputable section
namespace LambertVariation.Cube
open Finset Real Filter
open scoped Classical

open Sieve

open Congruence
open Regime
variable {a K H b d t i j n r v : ℕ} {f : ℕ → ℤ}

variable {A : Sequence 2 f} {S : Source plain f} {C : Supply S 2 d}
  {U : Setup S.a (8*d) H} {E : Finset ℕ}

theorem no_pack (hf : ∀ v, f v = 0 ∨ f v = 1) (s : Setting A C 1 H)
    (hE : ∀ z, plain.ready i C.k E z → ¬ S.stop 2 C.t d z)
    (hs : Suitable E 0 v) (hv : S.reach 2 C.t d v)
    (hV : Far (wheel S.a 1 (8*d+1) H+H) v) :
    ¬packing f (8*d) (width S.a 1 (8*d+1) H+wheel S.a 1 (8*d+1) H+v) (Icc 1 (8*d)) := by
  rintro ⟨G,hG,hP⟩
  let L := width S.a 1 (8*d+1) H
  let F := wheel S.a 1 (8*d+1) H
  choose m hm using fun j => common f (G j)
  have h1 (j) (hj : j ∈ Icc 1 (8*d)) : Far (L+F+v) (block (G j) (m j)) :=
    side_far (hG j hj).1 (hG j hj).2.2 _
  let T : Train (8*d) L := {
    m := fun j => block (G j) (m j)
    pos := fun j hj => (hG j hj).1.pos _
    far := fun j hj => (h1 j hj).mono (by omega)
    pair := fun j hj k hk hn => side_pair (hG j hj).1 (hG k hk).1 (hP j hj k hk hn)
  }
  have hc : F.Coprime T.size := Nat.coprime_prod_right_iff.mpr fun j hj =>
    (h1 j hj).unit (wheel_pos _ _ _ _) (by omega)
  have hx : v.Coprime T.size := Nat.coprime_prod_right_iff.mpr fun j hj =>
    (h1 j hj).unit (Nat.zero_lt_of_lt hs.1) (by omega)
  obtain ⟨u⟩ := hub S.ha 1 (8*d+1) H
  let Z : Setup S.a (8*d) H := ⟨u,T,s.high,hc⟩
  exact incompatible (U:=Z) hf s hE hs hv hV hx.symm G m
    (fun j hj => ⟨(hG j hj).1,(hG j hj).2.1⟩) (fun j _ => hm j) (fun _ _ => rfl)

theorem fixed (A : Sequence 2 f) :
    ∃ d H : ℕ, ∃ S : Source plain f, ∃ C : Supply S 2 d, Setting A C 1 H := by
  obtain ⟨S⟩ := source plain A
  obtain ⟨m,hm⟩ := eventually_atTop.1 (scales A S.a (Layout.balance S.a))
  obtain ⟨d,hd,⟨C⟩⟩ := S.unbounded A m
  have hs := hm d hd 1 (by simp [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)])
  obtain ⟨H,hH,hc⟩ := ((eventually_ge_atTop (8*d+1)).and
    (cut_exists (8*d) (2+2*(8*d)) (Nat.cast_nonneg (Layout.tariff S.a 1 C.t)))).exists
  exact ⟨d,H,S,C,hs,hH,hc⟩

theorem covering_primes (A : Sequence 2 f) (hf : ∀ v, f v = 0 ∨ f v = 1) :
    ∃ K L : ℕ, ∀ E, primes E → (∀ p ∈ E, L < p) → Cover f K E := by
  obtain ⟨d,H,S,C,s⟩ := fixed A
  let P := wheel S.a 1 (8*d+1) H + H
  obtain ⟨i,⟨E,hc,he⟩,hl⟩ := (C.upper.and (C.lower 0 (C.D+P))).exists
  obtain ⟨v,⟨hv,_⟩,hr⟩ := hl (E ∪ Icc 1 P) (by
    refine (card_union_le _ _).trans ?_
    simpa using Nat.add_le_add_right hc P)
  have hx : Far P v := by
    intro p hp hd
    by_contra! hu
    exact disjoint_left.mp hv.2.1 (Nat.mem_primeFactors.mpr ⟨hp,hd,
      (Nat.zero_lt_of_lt hv.1).ne'⟩) (mem_union_right _ (mem_Icc.mpr ⟨hp.one_le,hu⟩))
  have hs : Suitable E 0 v := ⟨hv.1,hv.2.1.mono_right subset_union_left,hv.2.2⟩
  refine ⟨8*d,?_⟩
  by_contra! h
  exact no_pack hf s he hs hr hx (pack _ _ h _)

end LambertVariation.Cube
