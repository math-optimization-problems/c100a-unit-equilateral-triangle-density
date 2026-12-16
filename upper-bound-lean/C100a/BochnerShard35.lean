module

public import C100a.BochnerSound
import C100a.BochnerShard33

@[expose] public section

namespace C100a

private theorem chOk_35_0 : checkBochnerSegs 31583104 32405760 [(31583104, 31783040), (31783040, 32015296), (32015296, 32241472), (32241472, 32405760)] = true := by decide +kernel
private theorem chOk_35_1 : checkBochnerSegs 32405760 32996672 [(32405760, 32523584), (32523584, 32627456), (32627456, 32755776), (32755776, 32996672)] = true := by decide +kernel
private theorem chOk_35_2 : checkBochnerSegs 32996672 33723200 [(32996672, 33302080), (33302080, 33477504), (33477504, 33607040), (33607040, 33723200)] = true := by decide +kernel
private theorem chOk_35_3 : checkBochnerSegs 33723200 34072512 [(33723200, 33824960), (33824960, 33911360), (33911360, 33989696), (33989696, 34072512)] = true := by decide +kernel
theorem bochShardOk_35 (ξ : ℝ) (hlo : fixedVal bochBase ((31583104 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((34072512 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((32405760 : Int) * gridStep)
  · exact checkBochnerSegs_sound 31583104 32405760 _ chOk_35_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((32996672 : Int) * gridStep)
    · exact checkBochnerSegs_sound 32405760 32996672 _ chOk_35_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((33723200 : Int) * gridStep)
      · exact checkBochnerSegs_sound 32996672 33723200 _ chOk_35_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        exact checkBochnerSegs_sound 33723200 34072512 _ chOk_35_3 ξ hlo hhi

end C100a
