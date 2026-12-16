module

public import C100a.BochnerSound
import C100a.BochnerShard43

@[expose] public section

namespace C100a

private theorem chOk_45_0 : checkBochnerSegs 62823488 63818688 [(62823488, 63112448), (63112448, 63379136), (63379136, 63627520), (63627520, 63818688)] = true := by decide +kernel
private theorem chOk_45_1 : checkBochnerSegs 63818688 64833856 [(63818688, 64025024), (64025024, 64353920), (64353920, 64630464), (64630464, 64833856)] = true := by decide +kernel
private theorem chOk_45_2 : checkBochnerSegs 64833856 65753216 [(64833856, 65037248), (65037248, 65293504), (65293504, 65540800), (65540800, 65753216)] = true := by decide +kernel
private theorem chOk_45_3 : checkBochnerSegs 65753216 66843136 [(65753216, 66064960), (66064960, 66413568), (66413568, 66665280), (66665280, 66843136)] = true := by decide +kernel
theorem bochShardOk_45 (ξ : ℝ) (hlo : fixedVal bochBase ((62823488 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((66843136 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((63818688 : Int) * gridStep)
  · exact checkBochnerSegs_sound 62823488 63818688 _ chOk_45_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((64833856 : Int) * gridStep)
    · exact checkBochnerSegs_sound 63818688 64833856 _ chOk_45_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((65753216 : Int) * gridStep)
      · exact checkBochnerSegs_sound 64833856 65753216 _ chOk_45_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        exact checkBochnerSegs_sound 65753216 66843136 _ chOk_45_3 ξ hlo hhi

end C100a
