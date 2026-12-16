module

public import C100a.BochnerSound
import C100a.BochnerShard9

@[expose] public section

namespace C100a

private theorem chOk_1_0 : checkBochnerSegs 928128 950720 [(928128, 935360), (935360, 941376), (941376, 946432), (946432, 950720)] = true := by decide +kernel
private theorem chOk_1_1 : checkBochnerSegs 950720 962880 [(950720, 954432), (954432, 957632), (957632, 960448), (960448, 962880)] = true := by decide +kernel
private theorem chOk_1_2 : checkBochnerSegs 962880 970432 [(962880, 965056), (965056, 967040), (967040, 968832), (968832, 970432)] = true := by decide +kernel
private theorem chOk_1_3 : checkBochnerSegs 970432 975616 [(970432, 971904), (971904, 973248), (973248, 974464), (974464, 975616)] = true := by decide +kernel
private theorem chOk_1_4 : checkBochnerSegs 975616 979712 [(975616, 976704), (976704, 977728), (977728, 978752), (978752, 979712)] = true := by decide +kernel
theorem bochShardOk_1 (ξ : ℝ) (hlo : fixedVal bochBase ((928128 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((979712 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((950720 : Int) * gridStep)
  · exact checkBochnerSegs_sound 928128 950720 _ chOk_1_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((962880 : Int) * gridStep)
    · exact checkBochnerSegs_sound 950720 962880 _ chOk_1_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((970432 : Int) * gridStep)
      · exact checkBochnerSegs_sound 962880 970432 _ chOk_1_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        by_cases hc3 : ξ ≤ fixedVal bochBase ((975616 : Int) * gridStep)
        · exact checkBochnerSegs_sound 970432 975616 _ chOk_1_3 ξ hlo hc3
        · have hlo := le_of_not_ge hc3
          exact checkBochnerSegs_sound 975616 979712 _ chOk_1_4 ξ hlo hhi

end C100a
