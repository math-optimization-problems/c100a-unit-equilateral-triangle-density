module

public import C100a.BochnerSound
import C100a.BochnerShard58

@[expose] public section

namespace C100a

private theorem chOk_60_0 : checkBochnerSegs 135662656 137115136 [(135662656, 135973504), (135973504, 136243584), (136243584, 136602048), (136602048, 137115136)] = true := by decide +kernel
private theorem chOk_60_1 : checkBochnerSegs 137115136 138734912 [(137115136, 137487232), (137487232, 137904128), (137904128, 138301120), (138301120, 138734912)] = true := by decide +kernel
private theorem chOk_60_2 : checkBochnerSegs 138734912 140201344 [(138734912, 139040896), (139040896, 139436480), (139436480, 139755904), (139755904, 140201344)] = true := by decide +kernel
private theorem chOk_60_3 : checkBochnerSegs 140201344 141772544 [(140201344, 140713536), (140713536, 141027008), (141027008, 141348736), (141348736, 141772544)] = true := by decide +kernel
theorem bochShardOk_60 (ξ : ℝ) (hlo : fixedVal bochBase ((135662656 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((141772544 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((137115136 : Int) * gridStep)
  · exact checkBochnerSegs_sound 135662656 137115136 _ chOk_60_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((138734912 : Int) * gridStep)
    · exact checkBochnerSegs_sound 137115136 138734912 _ chOk_60_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((140201344 : Int) * gridStep)
      · exact checkBochnerSegs_sound 138734912 140201344 _ chOk_60_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        exact checkBochnerSegs_sound 140201344 141772544 _ chOk_60_3 ξ hlo hhi

end C100a
