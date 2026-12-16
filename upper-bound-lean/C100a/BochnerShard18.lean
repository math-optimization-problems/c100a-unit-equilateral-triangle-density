module

public import C100a.BochnerSound
import C100a.BochnerShard14

@[expose] public section

namespace C100a

private theorem chOk_18_0 : checkBochnerSegs 9567680 9571200 [(9567680, 9569152), (9569152, 9571200)] = true := by decide +kernel
private theorem chOk_18_1 : checkBochnerSegs 9571200 9584448 [(9571200, 9572800), (9572800, 9575296), (9575296, 9579008), (9579008, 9584448)] = true := by decide +kernel
private theorem chOk_18_2 : checkBochnerSegs 9584448 9643648 [(9584448, 9592320), (9592320, 9603712), (9603712, 9620096), (9620096, 9643648)] = true := by decide +kernel
private theorem chOk_18_3 : checkBochnerSegs 9643648 9901056 [(9643648, 9677632), (9677632, 9726784), (9726784, 9797952), (9797952, 9901056)] = true := by decide +kernel
theorem bochShardOk_18 (ξ : ℝ) (hlo : fixedVal bochBase ((9567680 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((9901056 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((9571200 : Int) * gridStep)
  · exact checkBochnerSegs_sound 9567680 9571200 _ chOk_18_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((9584448 : Int) * gridStep)
    · exact checkBochnerSegs_sound 9571200 9584448 _ chOk_18_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((9643648 : Int) * gridStep)
      · exact checkBochnerSegs_sound 9584448 9643648 _ chOk_18_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        exact checkBochnerSegs_sound 9643648 9901056 _ chOk_18_3 ξ hlo hhi

end C100a
