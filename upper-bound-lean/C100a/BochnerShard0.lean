module

public import C100a.BochnerSound
import C100a.BochnerShard1

@[expose] public section

namespace C100a

private theorem chOk_0_0 : checkBochnerSegs 0 7680 [(0, 896), (896, 2048), (2048, 4032), (4032, 7680)] = true := by decide +kernel
private theorem chOk_0_1 : checkBochnerSegs 7680 98176 [(7680, 14528), (14528, 27392), (27392, 51712), (51712, 98176)] = true := by decide +kernel
private theorem chOk_0_2 : checkBochnerSegs 98176 701696 [(98176, 189696), (189696, 387968), (387968, 589888), (589888, 701696)] = true := by decide +kernel
private theorem chOk_0_3 : checkBochnerSegs 701696 876288 [(701696, 771968), (771968, 819136), (819136, 852224), (852224, 876288)] = true := by decide +kernel
private theorem chOk_0_4 : checkBochnerSegs 876288 928128 [(876288, 894336), (894336, 908288), (908288, 919296), (919296, 928128)] = true := by decide +kernel
theorem bochShardOk_0 (ξ : ℝ) (hlo : fixedVal bochBase ((0 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((928128 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((7680 : Int) * gridStep)
  · exact checkBochnerSegs_sound 0 7680 _ chOk_0_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((98176 : Int) * gridStep)
    · exact checkBochnerSegs_sound 7680 98176 _ chOk_0_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((701696 : Int) * gridStep)
      · exact checkBochnerSegs_sound 98176 701696 _ chOk_0_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        by_cases hc3 : ξ ≤ fixedVal bochBase ((876288 : Int) * gridStep)
        · exact checkBochnerSegs_sound 701696 876288 _ chOk_0_3 ξ hlo hc3
        · have hlo := le_of_not_ge hc3
          exact checkBochnerSegs_sound 876288 928128 _ chOk_0_4 ξ hlo hhi

end C100a
