module

public import C100a.BochnerSound
import C100a.BochnerShard11

@[expose] public section

namespace C100a

private theorem chOk_14_0 : checkBochnerSegs 6115520 6313024 [(6115520, 6140224), (6140224, 6177088), (6177088, 6232000), (6232000, 6313024)] = true := by decide +kernel
private theorem chOk_14_1 : checkBochnerSegs 6313024 6868352 [(6313024, 6428928), (6428928, 6579968), (6579968, 6731072), (6731072, 6868352)] = true := by decide +kernel
private theorem chOk_14_2 : checkBochnerSegs 6868352 7322880 [(6868352, 6996992), (6996992, 7116416), (7116416, 7224576), (7224576, 7322880)] = true := by decide +kernel
private theorem chOk_14_3 : checkBochnerSegs 7322880 7650432 [(7322880, 7414144), (7414144, 7499584), (7499584, 7578432), (7578432, 7650432)] = true := by decide +kernel
theorem bochShardOk_14 (ξ : ℝ) (hlo : fixedVal bochBase ((6115520 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((7650432 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((6313024 : Int) * gridStep)
  · exact checkBochnerSegs_sound 6115520 6313024 _ chOk_14_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((6868352 : Int) * gridStep)
    · exact checkBochnerSegs_sound 6313024 6868352 _ chOk_14_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((7322880 : Int) * gridStep)
      · exact checkBochnerSegs_sound 6868352 7322880 _ chOk_14_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        exact checkBochnerSegs_sound 7322880 7650432 _ chOk_14_3 ξ hlo hhi

end C100a
