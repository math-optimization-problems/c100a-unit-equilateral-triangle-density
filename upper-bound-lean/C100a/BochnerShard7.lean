module

public import C100a.BochnerSound
import C100a.BochnerShard5

@[expose] public section

namespace C100a

private theorem chOk_7_0 : checkBochnerSegs 2193472 2563392 [(2193472, 2285056), (2285056, 2396352), (2396352, 2489408), (2489408, 2563392)] = true := by decide +kernel
private theorem chOk_7_1 : checkBochnerSegs 2563392 2724672 [(2563392, 2621056), (2621056, 2665472), (2665472, 2699264), (2699264, 2724672)] = true := by decide +kernel
private theorem chOk_7_2 : checkBochnerSegs 2724672 2775872 [(2724672, 2743680), (2743680, 2757760), (2757760, 2768192), (2768192, 2775872)] = true := by decide +kernel
private theorem chOk_7_3 : checkBochnerSegs 2775872 2791040 [(2775872, 2781504), (2781504, 2785664), (2785664, 2788736), (2788736, 2791040)] = true := by decide +kernel
private theorem chOk_7_4 : checkBochnerSegs 2791040 2795968 [(2791040, 2792768), (2792768, 2794048), (2794048, 2795072), (2795072, 2795968)] = true := by decide +kernel
theorem bochShardOk_7 (ξ : ℝ) (hlo : fixedVal bochBase ((2193472 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((2795968 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((2563392 : Int) * gridStep)
  · exact checkBochnerSegs_sound 2193472 2563392 _ chOk_7_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((2724672 : Int) * gridStep)
    · exact checkBochnerSegs_sound 2563392 2724672 _ chOk_7_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((2775872 : Int) * gridStep)
      · exact checkBochnerSegs_sound 2724672 2775872 _ chOk_7_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        by_cases hc3 : ξ ≤ fixedVal bochBase ((2791040 : Int) * gridStep)
        · exact checkBochnerSegs_sound 2775872 2791040 _ chOk_7_3 ξ hlo hc3
        · have hlo := le_of_not_ge hc3
          exact checkBochnerSegs_sound 2791040 2795968 _ chOk_7_4 ξ hlo hhi

end C100a
