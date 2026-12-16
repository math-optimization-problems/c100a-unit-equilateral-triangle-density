module

public import C100a.BochnerSound
import C100a.BochnerShard62

@[expose] public section

namespace C100a

private theorem chOk_53_0 : checkBochnerSegs 97341632 98580544 [(97341632, 97716032), (97716032, 98009792), (98009792, 98302144), (98302144, 98580544)] = true := by decide +kernel
private theorem chOk_53_1 : checkBochnerSegs 98580544 99857024 [(98580544, 98908800), (98908800, 99175360), (99175360, 99515648), (99515648, 99857024)] = true := by decide +kernel
private theorem chOk_53_2 : checkBochnerSegs 99857024 101137024 [(99857024, 100094720), (100094720, 100402944), (100402944, 100831488), (100831488, 101137024)] = true := by decide +kernel
private theorem chOk_53_3 : checkBochnerSegs 101137024 102411008 [(101137024, 101460928), (101460928, 101732352), (101732352, 101999360), (101999360, 102411008)] = true := by decide +kernel
theorem bochShardOk_53 (ξ : ℝ) (hlo : fixedVal bochBase ((97341632 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((102411008 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((98580544 : Int) * gridStep)
  · exact checkBochnerSegs_sound 97341632 98580544 _ chOk_53_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((99857024 : Int) * gridStep)
    · exact checkBochnerSegs_sound 98580544 99857024 _ chOk_53_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((101137024 : Int) * gridStep)
      · exact checkBochnerSegs_sound 99857024 101137024 _ chOk_53_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        exact checkBochnerSegs_sound 101137024 102411008 _ chOk_53_3 ξ hlo hhi

end C100a
