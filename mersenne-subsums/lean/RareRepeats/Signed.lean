module

public import RareRepeats.FullSum
public import RareRepeats.Thin
public import RareRepeats.SignTail

@[expose] public section
noncomputable section
namespace RareRepeats
open Finset
open scoped Classical

open Trial Filter

theorem signed (hp : PrimeEstimate) (dy : DyadicEstimate)
    (x : ℚ) (hx : 0 < x) (hl : (x:ℝ) < W) (hd : Even x.den) :
    ∃ a b, Apart a b ∧ Endless a ∧ Endless b ∧ Liouville (subsum a) ∧ Liouville (subsum b) ∧
      (x:ℝ) = subsum a - subsum b := by
  have hz : Ready (fun _ => True) := by
    filter_upwards [ready_square] with n hn
    obtain ⟨s,hs,_⟩ := hn
    exact ⟨s,hs,fun _ _ => trivial⟩
  obtain ⟨d,hu,h⟩ := available hp
  obtain ⟨n,hn⟩ := eventually_atTop.mp ((h _ hz).and (eventually_ge_atTop 40))
  have hs : ReadyFrom d (fun _ => True) n := ⟨(hn n le_rfl).2,hu,fun N hN => (hn N hN).1⟩
  have ha : |(x:ℝ)| ≤ W := by rw [abs_of_pos (by exact_mod_cast hx)];exact hl.le
  obtain ⟨a,b,hab,he⟩ := initial_signs ha n
  have hr := (EvenDen.of_rat x hd).sub ((odd_prefix a n).add (odd_prefix b n).neg)
  rw [←sub_eq_add_neg] at hr
  obtain ⟨u,v,huv,hz',ht,hu',hv'⟩ := signed_tail fullSum (obstruction dy) hs hr he
  have ha' := splice_sum a u (fun i hi => (hz' i hi).1)
  have hb' := splice_sum b v (fun i hi => (hz' i hi).2)
  have hm : Liouville (subsum (splice n a u)) := by
    rw [ha'];exact hu' _ (odd_prefix a _).rational
  have hn' : Liouville (subsum (splice n b v)) := by
    rw [hb'];exact hv' _ (odd_prefix b _).rational
  refine ⟨_,_,?_,must_continue hm,must_continue hn',hm,hn',by linarith⟩
  intro i
  by_cases hi : i ≤ n
  · simpa [splice,hi] using hab i
  simpa [splice,hi] using huv i

end RareRepeats
