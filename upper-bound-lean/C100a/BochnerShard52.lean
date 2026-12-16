module

public import C100a.BochnerSound
import C100a.BochnerShard50

@[expose] public section

namespace C100a

private theorem chOk_52_0 : checkBochnerSegs 92842496 93824256 [(92842496, 93055232), (93055232, 93277632), (93277632, 93508096), (93508096, 93824256)] = true := by decide +kernel
private theorem chOk_52_1 : checkBochnerSegs 93824256 95089728 [(93824256, 94145600), (94145600, 94452672), (94452672, 94821504), (94821504, 95089728)] = true := by decide +kernel
private theorem chOk_52_2 : checkBochnerSegs 95089728 96249472 [(95089728, 95320128), (95320128, 95657024), (95657024, 96016064), (96016064, 96249472)] = true := by decide +kernel
private theorem chOk_52_3 : checkBochnerSegs 96249472 97341632 [(96249472, 96440384), (96440384, 96628544), (96628544, 96916928), (96916928, 97341632)] = true := by decide +kernel
theorem bochShardOk_52 (ξ : ℝ) (hlo : fixedVal bochBase ((92842496 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((97341632 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((93824256 : Int) * gridStep)
  · exact checkBochnerSegs_sound 92842496 93824256 _ chOk_52_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((95089728 : Int) * gridStep)
    · exact checkBochnerSegs_sound 93824256 95089728 _ chOk_52_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((96249472 : Int) * gridStep)
      · exact checkBochnerSegs_sound 95089728 96249472 _ chOk_52_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        exact checkBochnerSegs_sound 96249472 97341632 _ chOk_52_3 ξ hlo hhi

end C100a
