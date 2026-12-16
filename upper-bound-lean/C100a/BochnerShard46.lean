module

public import C100a.BochnerSound
import C100a.BochnerShard44

@[expose] public section

namespace C100a

private theorem chOk_46_0 : checkBochnerSegs 66843136 67398464 [(66843136, 66986688), (66986688, 67119040), (67119040, 67250304), (67250304, 67398464)] = true := by decide +kernel
private theorem chOk_46_1 : checkBochnerSegs 67398464 68467648 [(67398464, 67616256), (67616256, 67922240), (67922240, 68222784), (68222784, 68467648)] = true := by decide +kernel
private theorem chOk_46_2 : checkBochnerSegs 68467648 69523456 [(68467648, 68643072), (68643072, 68849536), (68849536, 69168128), (69168128, 69523456)] = true := by decide +kernel
private theorem chOk_46_3 : checkBochnerSegs 69523456 70358848 [(69523456, 69773952), (69773952, 69958848), (69958848, 70165632), (70165632, 70358848)] = true := by decide +kernel
theorem bochShardOk_46 (ξ : ℝ) (hlo : fixedVal bochBase ((66843136 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((70358848 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((67398464 : Int) * gridStep)
  · exact checkBochnerSegs_sound 66843136 67398464 _ chOk_46_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((68467648 : Int) * gridStep)
    · exact checkBochnerSegs_sound 67398464 68467648 _ chOk_46_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((69523456 : Int) * gridStep)
      · exact checkBochnerSegs_sound 68467648 69523456 _ chOk_46_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        exact checkBochnerSegs_sound 69523456 70358848 _ chOk_46_3 ξ hlo hhi

end C100a
