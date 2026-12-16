module

public import C100a.BochnerSound
import C100a.BochnerShard23

@[expose] public section

namespace C100a

private theorem chOk_25_0 : checkBochnerSegs 14369280 14594176 [(14369280, 14423360), (14423360, 14477888), (14477888, 14531776), (14531776, 14594176)] = true := by decide +kernel
private theorem chOk_25_1 : checkBochnerSegs 14594176 15179328 [(14594176, 14674112), (14674112, 14813632), (14813632, 15015104), (15015104, 15179328)] = true := by decide +kernel
private theorem chOk_25_2 : checkBochnerSegs 15179328 15602752 [(15179328, 15294784), (15294784, 15400640), (15400640, 15505728), (15505728, 15602752)] = true := by decide +kernel
private theorem chOk_25_3 : checkBochnerSegs 15602752 15847616 [(15602752, 15685184), (15685184, 15752064), (15752064, 15805312), (15805312, 15847616)] = true := by decide +kernel
theorem bochShardOk_25 (ξ : ℝ) (hlo : fixedVal bochBase ((14369280 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((15847616 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((14594176 : Int) * gridStep)
  · exact checkBochnerSegs_sound 14369280 14594176 _ chOk_25_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((15179328 : Int) * gridStep)
    · exact checkBochnerSegs_sound 14594176 15179328 _ chOk_25_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((15602752 : Int) * gridStep)
      · exact checkBochnerSegs_sound 15179328 15602752 _ chOk_25_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        exact checkBochnerSegs_sound 15602752 15847616 _ chOk_25_3 ξ hlo hhi

end C100a
