module

public import C100a.BochnerSound
import C100a.BochnerShard30

@[expose] public section

namespace C100a

private theorem chOk_32_0 : checkBochnerSegs 24394752 24983872 [(24394752, 24517568), (24517568, 24673280), (24673280, 24836160), (24836160, 24983872)] = true := by decide +kernel
private theorem chOk_32_1 : checkBochnerSegs 24983872 25637952 [(24983872, 25127808), (25127808, 25285568), (25285568, 25461824), (25461824, 25637952)] = true := by decide +kernel
private theorem chOk_32_2 : checkBochnerSegs 25637952 26341504 [(25637952, 25793472), (25793472, 25934528), (25934528, 26097728), (26097728, 26341504)] = true := by decide +kernel
private theorem chOk_32_3 : checkBochnerSegs 26341504 27082176 [(26341504, 26603264), (26603264, 26776320), (26776320, 26919488), (26919488, 27082176)] = true := by decide +kernel
theorem bochShardOk_32 (ξ : ℝ) (hlo : fixedVal bochBase ((24394752 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((27082176 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((24983872 : Int) * gridStep)
  · exact checkBochnerSegs_sound 24394752 24983872 _ chOk_32_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((25637952 : Int) * gridStep)
    · exact checkBochnerSegs_sound 24983872 25637952 _ chOk_32_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((26341504 : Int) * gridStep)
      · exact checkBochnerSegs_sound 25637952 26341504 _ chOk_32_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        exact checkBochnerSegs_sound 26341504 27082176 _ chOk_32_3 ξ hlo hhi

end C100a
