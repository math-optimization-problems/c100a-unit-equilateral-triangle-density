module

public import C100a.BochnerSound
import C100a.BochnerShard31

@[expose] public section

namespace C100a

private theorem chOk_33_0 : checkBochnerSegs 27082176 27501696 [(27082176, 27252096), (27252096, 27373120), (27373120, 27447488), (27447488, 27501696)] = true := by decide +kernel
private theorem chOk_33_1 : checkBochnerSegs 27501696 27674624 [(27501696, 27547648), (27547648, 27589760), (27589760, 27632064), (27632064, 27674624)] = true := by decide +kernel
private theorem chOk_33_2 : checkBochnerSegs 27674624 28101376 [(27674624, 27722304), (27722304, 27779776), (27779776, 27880064), (27880064, 28101376)] = true := by decide +kernel
private theorem chOk_33_3 : checkBochnerSegs 28101376 28958272 [(28101376, 28427840), (28427840, 28639104), (28639104, 28802368), (28802368, 28958272)] = true := by decide +kernel
theorem bochShardOk_33 (ξ : ℝ) (hlo : fixedVal bochBase ((27082176 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((28958272 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((27501696 : Int) * gridStep)
  · exact checkBochnerSegs_sound 27082176 27501696 _ chOk_33_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((27674624 : Int) * gridStep)
    · exact checkBochnerSegs_sound 27501696 27674624 _ chOk_33_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((28101376 : Int) * gridStep)
      · exact checkBochnerSegs_sound 27674624 28101376 _ chOk_33_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        exact checkBochnerSegs_sound 28101376 28958272 _ chOk_33_3 ξ hlo hhi

end C100a
