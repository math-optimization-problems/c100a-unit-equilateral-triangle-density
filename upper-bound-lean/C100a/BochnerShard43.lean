module

public import C100a.BochnerSound
import C100a.BochnerShard41

@[expose] public section

namespace C100a

private theorem chOk_43_0 : checkBochnerSegs 54996352 55823040 [(54996352, 55253120), (55253120, 55458048), (55458048, 55636480), (55636480, 55823040)] = true := by decide +kernel
private theorem chOk_43_1 : checkBochnerSegs 55823040 56790528 [(55823040, 56076160), (56076160, 56364608), (56364608, 56603904), (56603904, 56790528)] = true := by decide +kernel
private theorem chOk_43_2 : checkBochnerSegs 56790528 57859712 [(56790528, 56965504), (56965504, 57190848), (57190848, 57499648), (57499648, 57859712)] = true := by decide +kernel
private theorem chOk_43_3 : checkBochnerSegs 57859712 58777792 [(57859712, 58148032), (58148032, 58337024), (58337024, 58538752), (58538752, 58777792)] = true := by decide +kernel
theorem bochShardOk_43 (ξ : ℝ) (hlo : fixedVal bochBase ((54996352 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((58777792 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((55823040 : Int) * gridStep)
  · exact checkBochnerSegs_sound 54996352 55823040 _ chOk_43_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((56790528 : Int) * gridStep)
    · exact checkBochnerSegs_sound 55823040 56790528 _ chOk_43_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((57859712 : Int) * gridStep)
      · exact checkBochnerSegs_sound 56790528 57859712 _ chOk_43_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        exact checkBochnerSegs_sound 57859712 58777792 _ chOk_43_3 ξ hlo hhi

end C100a
