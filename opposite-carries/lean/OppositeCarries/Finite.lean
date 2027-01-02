module
public import OppositeCarries.Live

@[expose] public section

namespace OppositeCarries
open Finset Filter
open scoped Classical Topology
noncomputable section

set_option maxHeartbeats 2000000 in
theorem obstruction2 : ¬ Strategy 2 (cap 2) 0 (1/2) := by
  intro hs
  have h2 := hs.live
  have h3 := h2.force (by decide) (by decide) 2
    (by norm_num [w]) (by norm_num [w,scale])
  have h4 := h3.force (by decide) (by decide) 1
    (by norm_num [w]) (by norm_num [w,scale])
  have h5 := h4.force (by decide) (by decide) 2
    (by norm_num [w]) (by norm_num [w,scale])
  have h6 := h5.force (by decide) (by decide) 4
    (by norm_num [w]) (by norm_num [w,scale])
  have h7 := h6.force (by decide) (by decide) 1
    (by norm_num [w]) (by norm_num [w,scale])
  exact h7.miss (by decide) (by decide) 0
    (by norm_num [w]) (by norm_num [w,scale])

set_option maxHeartbeats 2000000 in
theorem obstruction3 : ¬ Strategy 3 (cap 3) 0 (1/3) := by
  intro hs
  have h2 := hs.live
  have h3 := h2.force (by decide) (by decide) 6
    (by norm_num [w]) (by norm_num [w,scale])
  have h4 := h3.force (by decide) (by decide) 5
    (by norm_num [w]) (by norm_num [w,scale])
  have h5 := h4.force (by decide) (by decide) 7
    (by norm_num [w]) (by norm_num [w,scale])
  have h6 := h5.force (by decide) (by decide) 6
    (by norm_num [w]) (by norm_num [w,scale])
  have h7 := h6.force (by decide) (by decide) 3
    (by norm_num [w]) (by norm_num [w,scale])
  exact h7.miss (by decide) (by decide) 6
    (by norm_num [w]) (by norm_num [w,scale])

set_option maxHeartbeats 2000000 in
theorem obstruction4 : ¬ Strategy 4 (cap 4) 0 (1/4) := by
  intro hs
  have h2 := hs.live
  have h3 := h2.force (by decide) (by decide) 12
    (by norm_num [w]) (by norm_num [w,scale])
  have h4 := h3.force (by decide) (by decide) 11
    (by norm_num [w]) (by norm_num [w,scale])
  have h5 := h4.force (by decide) (by decide) 13
    (by norm_num [w]) (by norm_num [w,scale])
  have h6 := h5.force (by decide) (by decide) 11
    (by norm_num [w]) (by norm_num [w,scale])
  have h7 := h6.force (by decide) (by decide) 12
    (by norm_num [w]) (by norm_num [w,scale])
  have h8 := h7.force (by decide) (by decide) 15
    (by norm_num [w]) (by norm_num [w,scale])
  have h9 := h8.force (by decide) (by decide) 7
    (by norm_num [w]) (by norm_num [w,scale])
  have h10 := h9.force (by decide) (by decide) 1
    (by norm_num [w]) (by norm_num [w,scale])
  have h11 := h10.force (by decide) (by decide) 12
    (by norm_num [w]) (by norm_num [w,scale])
  have h12 := h11.force (by decide) (by decide) 11
    (by norm_num [w]) (by norm_num [w,scale])
  exact h12.miss (by decide) (by decide) 2
    (by norm_num [w]) (by norm_num [w,scale])

end
end OppositeCarries
