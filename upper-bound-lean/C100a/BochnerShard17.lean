module

public import C100a.BochnerSound
import C100a.BochnerShard13

@[expose] public section

namespace C100a

private theorem chOk_17_0 : checkBochnerSegs 9559744 9562496 [(9559744, 9561344), (9561344, 9562496)] = true := by decide +kernel
private theorem chOk_17_1 : checkBochnerSegs 9562496 9564160 [(9562496, 9563392), (9563392, 9564160)] = true := by decide +kernel
private theorem chOk_17_2 : checkBochnerSegs 9564160 9565696 [(9564160, 9564928), (9564928, 9565696)] = true := by decide +kernel
private theorem chOk_17_3 : checkBochnerSegs 9565696 9567680 [(9565696, 9566592), (9566592, 9567680)] = true := by decide +kernel
theorem bochShardOk_17 (ξ : ℝ) (hlo : fixedVal bochBase ((9559744 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((9567680 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((9562496 : Int) * gridStep)
  · exact checkBochnerSegs_sound 9559744 9562496 _ chOk_17_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((9564160 : Int) * gridStep)
    · exact checkBochnerSegs_sound 9562496 9564160 _ chOk_17_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((9565696 : Int) * gridStep)
      · exact checkBochnerSegs_sound 9564160 9565696 _ chOk_17_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        exact checkBochnerSegs_sound 9565696 9567680 _ chOk_17_3 ξ hlo hhi

end C100a
