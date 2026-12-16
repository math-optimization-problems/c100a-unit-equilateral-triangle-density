module

public import C100a.BochnerSound
import C100a.BochnerShard2

@[expose] public section

namespace C100a

private theorem chOk_54_0 : checkBochnerSegs 102411008 103622144 [(102411008, 102718144), (102718144, 103050048), (103050048, 103334464), (103334464, 103622144)] = true := by decide +kernel
private theorem chOk_54_1 : checkBochnerSegs 103622144 104934336 [(103622144, 103966592), (103966592, 104344512), (104344512, 104649664), (104649664, 104934336)] = true := by decide +kernel
private theorem chOk_54_2 : checkBochnerSegs 104934336 106368128 [(104934336, 105195840), (105195840, 105625856), (105625856, 105971264), (105971264, 106368128)] = true := by decide +kernel
private theorem chOk_54_3 : checkBochnerSegs 106368128 107610176 [(106368128, 106630656), (106630656, 106852096), (106852096, 107261952), (107261952, 107610176)] = true := by decide +kernel
theorem bochShardOk_54 (ξ : ℝ) (hlo : fixedVal bochBase ((102411008 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((107610176 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((103622144 : Int) * gridStep)
  · exact checkBochnerSegs_sound 102411008 103622144 _ chOk_54_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((104934336 : Int) * gridStep)
    · exact checkBochnerSegs_sound 103622144 104934336 _ chOk_54_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((106368128 : Int) * gridStep)
      · exact checkBochnerSegs_sound 104934336 106368128 _ chOk_54_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        exact checkBochnerSegs_sound 106368128 107610176 _ chOk_54_3 ξ hlo hhi

end C100a
