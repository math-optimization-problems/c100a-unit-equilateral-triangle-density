module

public import C100a.BochnerSound
import C100a.BochnerShard3

@[expose] public section

namespace C100a

private theorem chOk_2_0 : checkBochnerSegs 979712 983360 [(979712, 980672), (980672, 981568), (981568, 982464), (982464, 983360)] = true := by decide +kernel
private theorem chOk_2_1 : checkBochnerSegs 983360 986944 [(983360, 984256), (984256, 985152), (985152, 986048), (986048, 986944)] = true := by decide +kernel
private theorem chOk_2_2 : checkBochnerSegs 986944 990656 [(986944, 987840), (987840, 988736), (988736, 989696), (989696, 990656)] = true := by decide +kernel
private theorem chOk_2_3 : checkBochnerSegs 990656 994816 [(990656, 991680), (991680, 992704), (992704, 993728), (993728, 994816)] = true := by decide +kernel
private theorem chOk_2_4 : checkBochnerSegs 994816 999424 [(994816, 995904), (995904, 997056), (997056, 998208), (998208, 999424)] = true := by decide +kernel
theorem bochShardOk_2 (ξ : ℝ) (hlo : fixedVal bochBase ((979712 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((999424 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((983360 : Int) * gridStep)
  · exact checkBochnerSegs_sound 979712 983360 _ chOk_2_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((986944 : Int) * gridStep)
    · exact checkBochnerSegs_sound 983360 986944 _ chOk_2_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((990656 : Int) * gridStep)
      · exact checkBochnerSegs_sound 986944 990656 _ chOk_2_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        by_cases hc3 : ξ ≤ fixedVal bochBase ((994816 : Int) * gridStep)
        · exact checkBochnerSegs_sound 990656 994816 _ chOk_2_3 ξ hlo hc3
        · have hlo := le_of_not_ge hc3
          exact checkBochnerSegs_sound 994816 999424 _ chOk_2_4 ξ hlo hhi

end C100a
