module

public import C100a.BochnerSound
import C100a.BochnerShard12

@[expose] public section

namespace C100a

private theorem chOk_15_0 : checkBochnerSegs 7650432 7932800 [(7650432, 7718016), (7718016, 7785408), (7785408, 7853952), (7853952, 7932800)] = true := by decide +kernel
private theorem chOk_15_1 : checkBochnerSegs 7932800 8479360 [(7932800, 8033280), (8033280, 8168256), (8168256, 8340480), (8340480, 8479360)] = true := by decide +kernel
private theorem chOk_15_2 : checkBochnerSegs 8479360 8918656 [(8479360, 8591488), (8591488, 8696512), (8696512, 8801920), (8801920, 8918656)] = true := by decide +kernel
private theorem chOk_15_3 : checkBochnerSegs 8918656 9366912 [(8918656, 9055680), (9055680, 9185792), (9185792, 9289152), (9289152, 9366912)] = true := by decide +kernel
theorem bochShardOk_15 (ξ : ℝ) (hlo : fixedVal bochBase ((7650432 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((9366912 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((7932800 : Int) * gridStep)
  · exact checkBochnerSegs_sound 7650432 7932800 _ chOk_15_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((8479360 : Int) * gridStep)
    · exact checkBochnerSegs_sound 7932800 8479360 _ chOk_15_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((8918656 : Int) * gridStep)
      · exact checkBochnerSegs_sound 8479360 8918656 _ chOk_15_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        exact checkBochnerSegs_sound 8918656 9366912 _ chOk_15_3 ξ hlo hhi

end C100a
