module

public import C100a.BochnerSound
import C100a.BochnerShard16

@[expose] public section

namespace C100a

private theorem chOk_13_0 : checkBochnerSegs 6063232 6063488 [(6063232, 6063488)] = true := by decide +kernel
private theorem chOk_13_1 : checkBochnerSegs 6063488 6067328 [(6063488, 6065408), (6065408, 6067328)] = true := by decide +kernel
private theorem chOk_13_2 : checkBochnerSegs 6067328 6075456 [(6067328, 6068352), (6068352, 6069888), (6069888, 6072128), (6072128, 6075456)] = true := by decide +kernel
private theorem chOk_13_3 : checkBochnerSegs 6075456 6115520 [(6075456, 6080448), (6080448, 6087872), (6087872, 6098944), (6098944, 6115520)] = true := by decide +kernel
theorem bochShardOk_13 (ξ : ℝ) (hlo : fixedVal bochBase ((6063232 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((6115520 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((6063488 : Int) * gridStep)
  · exact checkBochnerSegs_sound 6063232 6063488 _ chOk_13_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((6067328 : Int) * gridStep)
    · exact checkBochnerSegs_sound 6063488 6067328 _ chOk_13_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((6075456 : Int) * gridStep)
      · exact checkBochnerSegs_sound 6067328 6075456 _ chOk_13_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        exact checkBochnerSegs_sound 6075456 6115520 _ chOk_13_3 ξ hlo hhi

end C100a
