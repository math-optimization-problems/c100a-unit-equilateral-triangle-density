module

public import C100a.BochnerSound
import C100a.BochnerShard6

@[expose] public section

namespace C100a

private theorem chOk_8_0 : checkBochnerSegs 2795968 2799744 [(2795968, 2796864), (2796864, 2797760), (2797760, 2798656), (2798656, 2799744)] = true := by decide +kernel
private theorem chOk_8_1 : checkBochnerSegs 2799744 2808448 [(2799744, 2801088), (2801088, 2802880), (2802880, 2805248), (2805248, 2808448)] = true := by decide +kernel
private theorem chOk_8_2 : checkBochnerSegs 2808448 2838720 [(2808448, 2812864), (2812864, 2818880), (2818880, 2827200), (2827200, 2838720)] = true := by decide +kernel
private theorem chOk_8_3 : checkBochnerSegs 2838720 2952896 [(2838720, 2854720), (2854720, 2877056), (2877056, 2908416), (2908416, 2952896)] = true := by decide +kernel
private theorem chOk_8_4 : checkBochnerSegs 2952896 3445696 [(2952896, 3016832), (3016832, 3110208), (3110208, 3249024), (3249024, 3445696)] = true := by decide +kernel
theorem bochShardOk_8 (ξ : ℝ) (hlo : fixedVal bochBase ((2795968 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((3445696 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((2799744 : Int) * gridStep)
  · exact checkBochnerSegs_sound 2795968 2799744 _ chOk_8_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((2808448 : Int) * gridStep)
    · exact checkBochnerSegs_sound 2799744 2808448 _ chOk_8_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((2838720 : Int) * gridStep)
      · exact checkBochnerSegs_sound 2808448 2838720 _ chOk_8_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        by_cases hc3 : ξ ≤ fixedVal bochBase ((2952896 : Int) * gridStep)
        · exact checkBochnerSegs_sound 2838720 2952896 _ chOk_8_3 ξ hlo hc3
        · have hlo := le_of_not_ge hc3
          exact checkBochnerSegs_sound 2952896 3445696 _ chOk_8_4 ξ hlo hhi

end C100a
