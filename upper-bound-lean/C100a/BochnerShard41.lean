module

public import C100a.BochnerSound
import C100a.BochnerShard39

@[expose] public section

namespace C100a

private theorem chOk_41_0 : checkBochnerSegs 48236160 49094400 [(48236160, 48450240), (48450240, 48684544), (48684544, 48917056), (48917056, 49094400)] = true := by decide +kernel
private theorem chOk_41_1 : checkBochnerSegs 49094400 49994816 [(49094400, 49255680), (49255680, 49466176), (49466176, 49733312), (49733312, 49994816)] = true := by decide +kernel
private theorem chOk_41_2 : checkBochnerSegs 49994816 50606976 [(49994816, 50233216), (50233216, 50396480), (50396480, 50510528), (50510528, 50606976)] = true := by decide +kernel
private theorem chOk_41_3 : checkBochnerSegs 50606976 51554944 [(50606976, 50707840), (50707840, 50848256), (50848256, 51170368), (51170368, 51554944)] = true := by decide +kernel
theorem bochShardOk_41 (ξ : ℝ) (hlo : fixedVal bochBase ((48236160 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((51554944 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((49094400 : Int) * gridStep)
  · exact checkBochnerSegs_sound 48236160 49094400 _ chOk_41_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((49994816 : Int) * gridStep)
    · exact checkBochnerSegs_sound 49094400 49994816 _ chOk_41_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((50606976 : Int) * gridStep)
      · exact checkBochnerSegs_sound 49994816 50606976 _ chOk_41_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        exact checkBochnerSegs_sound 50606976 51554944 _ chOk_41_3 ξ hlo hhi

end C100a
