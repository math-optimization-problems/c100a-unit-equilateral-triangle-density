module

public import C100a.BochnerSound
import C100a.BochnerShard57

@[expose] public section

namespace C100a

private theorem chOk_59_0 : checkBochnerSegs 129643968 131099008 [(129643968, 129921152), (129921152, 130354432), (130354432, 130760896), (130760896, 131099008)] = true := by decide +kernel
private theorem chOk_59_1 : checkBochnerSegs 131099008 132553344 [(131099008, 131396224), (131396224, 131825984), (131825984, 132267136), (132267136, 132553344)] = true := by decide +kernel
private theorem chOk_59_2 : checkBochnerSegs 132553344 134104192 [(132553344, 132912512), (132912512, 133242240), (133242240, 133675712), (133675712, 134104192)] = true := by decide +kernel
private theorem chOk_59_3 : checkBochnerSegs 134104192 135662656 [(134104192, 134483328), (134483328, 134829632), (134829632, 135241344), (135241344, 135662656)] = true := by decide +kernel
theorem bochShardOk_59 (ξ : ℝ) (hlo : fixedVal bochBase ((129643968 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((135662656 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((131099008 : Int) * gridStep)
  · exact checkBochnerSegs_sound 129643968 131099008 _ chOk_59_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((132553344 : Int) * gridStep)
    · exact checkBochnerSegs_sound 131099008 132553344 _ chOk_59_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((134104192 : Int) * gridStep)
      · exact checkBochnerSegs_sound 132553344 134104192 _ chOk_59_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        exact checkBochnerSegs_sound 134104192 135662656 _ chOk_59_3 ξ hlo hhi

end C100a
