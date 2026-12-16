module

public import C100a.BochnerSound
import C100a.BochnerShard37

@[expose] public section

namespace C100a

private theorem chOk_39_0 : checkBochnerSegs 42216256 42929280 [(42216256, 42389760), (42389760, 42537344), (42537344, 42699328), (42699328, 42929280)] = true := by decide +kernel
private theorem chOk_39_1 : checkBochnerSegs 42929280 43910656 [(42929280, 43201984), (43201984, 43477824), (43477824, 43739584), (43739584, 43910656)] = true := by decide +kernel
private theorem chOk_39_2 : checkBochnerSegs 43910656 44406400 [(43910656, 44020096), (44020096, 44113728), (44113728, 44225344), (44225344, 44406400)] = true := by decide +kernel
private theorem chOk_39_3 : checkBochnerSegs 44406400 45243392 [(44406400, 44680320), (44680320, 44905344), (44905344, 45072320), (45072320, 45243392)] = true := by decide +kernel
theorem bochShardOk_39 (ξ : ℝ) (hlo : fixedVal bochBase ((42216256 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((45243392 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((42929280 : Int) * gridStep)
  · exact checkBochnerSegs_sound 42216256 42929280 _ chOk_39_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((43910656 : Int) * gridStep)
    · exact checkBochnerSegs_sound 42929280 43910656 _ chOk_39_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((44406400 : Int) * gridStep)
      · exact checkBochnerSegs_sound 43910656 44406400 _ chOk_39_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        exact checkBochnerSegs_sound 44406400 45243392 _ chOk_39_3 ξ hlo hhi

end C100a
