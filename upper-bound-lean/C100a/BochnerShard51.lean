module

public import C100a.BochnerSound
import C100a.BochnerShard49

@[expose] public section

namespace C100a

private theorem chOk_51_0 : checkBochnerSegs 88143168 89480192 [(88143168, 88478720), (88478720, 88737152), (88737152, 89112384), (89112384, 89480192)] = true := by decide +kernel
private theorem chOk_51_1 : checkBochnerSegs 89480192 90444096 [(89480192, 89761024), (89761024, 90012608), (90012608, 90222144), (90222144, 90444096)] = true := by decide +kernel
private theorem chOk_51_2 : checkBochnerSegs 90444096 91658048 [(90444096, 90839360), (90839360, 91247552), (91247552, 91470848), (91470848, 91658048)] = true := by decide +kernel
private theorem chOk_51_3 : checkBochnerSegs 91658048 92842496 [(91658048, 91905216), (91905216, 92227328), (92227328, 92564928), (92564928, 92842496)] = true := by decide +kernel
theorem bochShardOk_51 (ξ : ℝ) (hlo : fixedVal bochBase ((88143168 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((92842496 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((89480192 : Int) * gridStep)
  · exact checkBochnerSegs_sound 88143168 89480192 _ chOk_51_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((90444096 : Int) * gridStep)
    · exact checkBochnerSegs_sound 89480192 90444096 _ chOk_51_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((91658048 : Int) * gridStep)
      · exact checkBochnerSegs_sound 90444096 91658048 _ chOk_51_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        exact checkBochnerSegs_sound 91658048 92842496 _ chOk_51_3 ξ hlo hhi

end C100a
