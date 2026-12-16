module

public import C100a.BochnerSound
import C100a.BochnerShard51

@[expose] public section

namespace C100a

private theorem chOk_10_0 : checkBochnerSegs 4623872 4638912 [(4623872, 4628800), (4628800, 4632832), (4632832, 4636160), (4636160, 4638912)] = true := by decide +kernel
private theorem chOk_10_1 : checkBochnerSegs 4638912 4646912 [(4638912, 4641280), (4641280, 4643328), (4643328, 4645184), (4645184, 4646912)] = true := by decide +kernel
private theorem chOk_10_2 : checkBochnerSegs 4646912 4654144 [(4646912, 4648640), (4648640, 4650368), (4650368, 4652160), (4652160, 4654144)] = true := by decide +kernel
private theorem chOk_10_3 : checkBochnerSegs 4654144 4666432 [(4654144, 4656448), (4656448, 4659136), (4659136, 4662400), (4662400, 4666432)] = true := by decide +kernel
theorem bochShardOk_10 (ξ : ℝ) (hlo : fixedVal bochBase ((4623872 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((4666432 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((4638912 : Int) * gridStep)
  · exact checkBochnerSegs_sound 4623872 4638912 _ chOk_10_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((4646912 : Int) * gridStep)
    · exact checkBochnerSegs_sound 4638912 4646912 _ chOk_10_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((4654144 : Int) * gridStep)
      · exact checkBochnerSegs_sound 4646912 4654144 _ chOk_10_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        exact checkBochnerSegs_sound 4654144 4666432 _ chOk_10_3 ξ hlo hhi

end C100a
