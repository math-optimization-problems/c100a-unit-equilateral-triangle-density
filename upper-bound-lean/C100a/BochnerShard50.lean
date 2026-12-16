module

public import C100a.BochnerSound
import C100a.BochnerShard48

@[expose] public section

namespace C100a

private theorem chOk_50_0 : checkBochnerSegs 83591936 84781952 [(83591936, 83804160), (83804160, 84096064), (84096064, 84485184), (84485184, 84781952)] = true := by decide +kernel
private theorem chOk_50_1 : checkBochnerSegs 84781952 85661312 [(84781952, 84984960), (84984960, 85161216), (85161216, 85373504), (85373504, 85661312)] = true := by decide +kernel
private theorem chOk_50_2 : checkBochnerSegs 85661312 86933760 [(85661312, 86096384), (86096384, 86413568), (86413568, 86696576), (86696576, 86933760)] = true := by decide +kernel
private theorem chOk_50_3 : checkBochnerSegs 86933760 88143168 [(86933760, 87278336), (87278336, 87584448), (87584448, 87851392), (87851392, 88143168)] = true := by decide +kernel
theorem bochShardOk_50 (ξ : ℝ) (hlo : fixedVal bochBase ((83591936 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((88143168 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((84781952 : Int) * gridStep)
  · exact checkBochnerSegs_sound 83591936 84781952 _ chOk_50_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((85661312 : Int) * gridStep)
    · exact checkBochnerSegs_sound 84781952 85661312 _ chOk_50_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((86933760 : Int) * gridStep)
      · exact checkBochnerSegs_sound 85661312 86933760 _ chOk_50_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        exact checkBochnerSegs_sound 86933760 88143168 _ chOk_50_3 ξ hlo hhi

end C100a
