module

public import C100a.BochnerSound
import C100a.BochnerShard42

@[expose] public section

namespace C100a

private theorem chOk_44_0 : checkBochnerSegs 58777792 59835008 [(58777792, 58988160), (58988160, 59204032), (59204032, 59513664), (59513664, 59835008)] = true := by decide +kernel
private theorem chOk_44_1 : checkBochnerSegs 59835008 60793408 [(59835008, 60086912), (60086912, 60305728), (60305728, 60548928), (60548928, 60793408)] = true := by decide +kernel
private theorem chOk_44_2 : checkBochnerSegs 60793408 61886208 [(60793408, 61038400), (61038400, 61334208), (61334208, 61638272), (61638272, 61886208)] = true := by decide +kernel
private theorem chOk_44_3 : checkBochnerSegs 61886208 62823488 [(61886208, 62073024), (62073024, 62267968), (62267968, 62525248), (62525248, 62823488)] = true := by decide +kernel
theorem bochShardOk_44 (ξ : ℝ) (hlo : fixedVal bochBase ((58777792 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((62823488 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((59835008 : Int) * gridStep)
  · exact checkBochnerSegs_sound 58777792 59835008 _ chOk_44_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((60793408 : Int) * gridStep)
    · exact checkBochnerSegs_sound 59835008 60793408 _ chOk_44_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((61886208 : Int) * gridStep)
      · exact checkBochnerSegs_sound 60793408 61886208 _ chOk_44_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        exact checkBochnerSegs_sound 61886208 62823488 _ chOk_44_3 ξ hlo hhi

end C100a
