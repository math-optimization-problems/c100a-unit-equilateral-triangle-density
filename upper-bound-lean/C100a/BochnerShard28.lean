module

public import C100a.BochnerSound
import C100a.BochnerShard26

@[expose] public section

namespace C100a

private theorem chOk_28_0 : checkBochnerSegs 17008064 17292352 [(17008064, 17077760), (17077760, 17146688), (17146688, 17215616), (17215616, 17292352)] = true := by decide +kernel
private theorem chOk_28_1 : checkBochnerSegs 17292352 17662528 [(17292352, 17380800), (17380800, 17477568), (17477568, 17570304), (17570304, 17662528)] = true := by decide +kernel
private theorem chOk_28_2 : checkBochnerSegs 17662528 18230336 [(17662528, 17759616), (17759616, 17891456), (17891456, 18063552), (18063552, 18230336)] = true := by decide +kernel
private theorem chOk_28_3 : checkBochnerSegs 18230336 18694848 [(18230336, 18372224), (18372224, 18498880), (18498880, 18607936), (18607936, 18694848)] = true := by decide +kernel
theorem bochShardOk_28 (ξ : ℝ) (hlo : fixedVal bochBase ((17008064 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((18694848 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((17292352 : Int) * gridStep)
  · exact checkBochnerSegs_sound 17008064 17292352 _ chOk_28_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((17662528 : Int) * gridStep)
    · exact checkBochnerSegs_sound 17292352 17662528 _ chOk_28_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((18230336 : Int) * gridStep)
      · exact checkBochnerSegs_sound 17662528 18230336 _ chOk_28_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        exact checkBochnerSegs_sound 18230336 18694848 _ chOk_28_3 ξ hlo hhi

end C100a
