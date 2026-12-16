module

public import C100a.BochnerSound
import C100a.BochnerShard15

@[expose] public section

namespace C100a

private theorem chOk_16_0 : checkBochnerSegs 9366912 9514560 [(9366912, 9423808), (9423808, 9464704), (9464704, 9493888), (9493888, 9514560)] = true := by decide +kernel
private theorem chOk_16_1 : checkBochnerSegs 9514560 9551360 [(9514560, 9529088), (9529088, 9539328), (9539328, 9546432), (9546432, 9551360)] = true := by decide +kernel
private theorem chOk_16_2 : checkBochnerSegs 9551360 9559296 [(9551360, 9554752), (9554752, 9556992), (9556992, 9558400), (9558400, 9559296)] = true := by decide +kernel
private theorem chOk_16_3 : checkBochnerSegs 9559296 9559744 [(9559296, 9559744)] = true := by decide +kernel
theorem bochShardOk_16 (ξ : ℝ) (hlo : fixedVal bochBase ((9366912 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((9559744 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((9514560 : Int) * gridStep)
  · exact checkBochnerSegs_sound 9366912 9514560 _ chOk_16_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((9551360 : Int) * gridStep)
    · exact checkBochnerSegs_sound 9514560 9551360 _ chOk_16_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((9559296 : Int) * gridStep)
      · exact checkBochnerSegs_sound 9551360 9559296 _ chOk_16_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        exact checkBochnerSegs_sound 9559296 9559744 _ chOk_16_3 ξ hlo hhi

end C100a
