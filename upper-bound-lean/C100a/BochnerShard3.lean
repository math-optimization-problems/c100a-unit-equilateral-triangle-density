module

public import C100a.BochnerSound
import C100a.BochnerShard8

@[expose] public section

namespace C100a

private theorem chOk_3_0 : checkBochnerSegs 999424 1004544 [(999424, 1000640), (1000640, 1001920), (1001920, 1003200), (1003200, 1004544)] = true := by decide +kernel
private theorem chOk_3_1 : checkBochnerSegs 1004544 1010112 [(1004544, 1005888), (1005888, 1007296), (1007296, 1008704), (1008704, 1010112)] = true := by decide +kernel
private theorem chOk_3_2 : checkBochnerSegs 1010112 1015936 [(1010112, 1011520), (1011520, 1012992), (1012992, 1014464), (1014464, 1015936)] = true := by decide +kernel
private theorem chOk_3_3 : checkBochnerSegs 1015936 1021632 [(1015936, 1017408), (1017408, 1018816), (1018816, 1020224), (1020224, 1021632)] = true := by decide +kernel
private theorem chOk_3_4 : checkBochnerSegs 1021632 1027200 [(1021632, 1023040), (1023040, 1024448), (1024448, 1025856), (1025856, 1027200)] = true := by decide +kernel
theorem bochShardOk_3 (ξ : ℝ) (hlo : fixedVal bochBase ((999424 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((1027200 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((1004544 : Int) * gridStep)
  · exact checkBochnerSegs_sound 999424 1004544 _ chOk_3_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((1010112 : Int) * gridStep)
    · exact checkBochnerSegs_sound 1004544 1010112 _ chOk_3_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((1015936 : Int) * gridStep)
      · exact checkBochnerSegs_sound 1010112 1015936 _ chOk_3_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        by_cases hc3 : ξ ≤ fixedVal bochBase ((1021632 : Int) * gridStep)
        · exact checkBochnerSegs_sound 1015936 1021632 _ chOk_3_3 ξ hlo hc3
        · have hlo := le_of_not_ge hc3
          exact checkBochnerSegs_sound 1021632 1027200 _ chOk_3_4 ξ hlo hhi

end C100a
