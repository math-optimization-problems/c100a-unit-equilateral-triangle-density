module

public import C100a.BochnerSound
import C100a.BochnerShard0

@[expose] public section

namespace C100a

private theorem chOk_55_0 : checkBochnerSegs 107610176 109029568 [(107610176, 107904640), (107904640, 108223296), (108223296, 108513856), (108513856, 109029568)] = true := by decide +kernel
private theorem chOk_55_1 : checkBochnerSegs 109029568 110262464 [(109029568, 109370688), (109370688, 109694272), (109694272, 109979840), (109979840, 110262464)] = true := by decide +kernel
private theorem chOk_55_2 : checkBochnerSegs 110262464 111721408 [(110262464, 110625152), (110625152, 111027584), (111027584, 111417472), (111417472, 111721408)] = true := by decide +kernel
private theorem chOk_55_3 : checkBochnerSegs 111721408 113133376 [(111721408, 112148416), (112148416, 112551936), (112551936, 112876800), (112876800, 113133376)] = true := by decide +kernel
theorem bochShardOk_55 (ξ : ℝ) (hlo : fixedVal bochBase ((107610176 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((113133376 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((109029568 : Int) * gridStep)
  · exact checkBochnerSegs_sound 107610176 109029568 _ chOk_55_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((110262464 : Int) * gridStep)
    · exact checkBochnerSegs_sound 109029568 110262464 _ chOk_55_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((111721408 : Int) * gridStep)
      · exact checkBochnerSegs_sound 110262464 111721408 _ chOk_55_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        exact checkBochnerSegs_sound 111721408 113133376 _ chOk_55_3 ξ hlo hhi

end C100a
