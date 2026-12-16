module

public import C100a.BochnerSound
import C100a.BochnerShard19

@[expose] public section

namespace C100a

private theorem chOk_23_0 : checkBochnerSegs 12122624 12313600 [(12122624, 12186368), (12186368, 12235392), (12235392, 12275968), (12275968, 12313600)] = true := by decide +kernel
private theorem chOk_23_1 : checkBochnerSegs 12313600 12492160 [(12313600, 12351424), (12351424, 12391040), (12391040, 12436800), (12436800, 12492160)] = true := by decide +kernel
private theorem chOk_23_2 : checkBochnerSegs 12492160 12823424 [(12492160, 12559232), (12559232, 12638208), (12638208, 12726912), (12726912, 12823424)] = true := by decide +kernel
private theorem chOk_23_3 : checkBochnerSegs 12823424 13269440 [(12823424, 12928768), (12928768, 13046144), (13046144, 13167552), (13167552, 13269440)] = true := by decide +kernel
theorem bochShardOk_23 (ξ : ℝ) (hlo : fixedVal bochBase ((12122624 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((13269440 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((12313600 : Int) * gridStep)
  · exact checkBochnerSegs_sound 12122624 12313600 _ chOk_23_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((12492160 : Int) * gridStep)
    · exact checkBochnerSegs_sound 12313600 12492160 _ chOk_23_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((12823424 : Int) * gridStep)
      · exact checkBochnerSegs_sound 12492160 12823424 _ chOk_23_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        exact checkBochnerSegs_sound 12823424 13269440 _ chOk_23_3 ξ hlo hhi

end C100a
