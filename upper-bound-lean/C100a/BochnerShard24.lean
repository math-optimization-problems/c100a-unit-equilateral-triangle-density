module

public import C100a.BochnerSound
import C100a.BochnerShard22

@[expose] public section

namespace C100a

private theorem chOk_24_0 : checkBochnerSegs 13269440 13497856 [(13269440, 13349056), (13349056, 13410112), (13410112, 13457984), (13457984, 13497856)] = true := by decide +kernel
private theorem chOk_24_1 : checkBochnerSegs 13497856 13657856 [(13497856, 13534912), (13534912, 13572032), (13572032, 13611264), (13611264, 13657856)] = true := by decide +kernel
private theorem chOk_24_2 : checkBochnerSegs 13657856 14013120 [(13657856, 13716800), (13716800, 13793152), (13793152, 13890816), (13890816, 14013120)] = true := by decide +kernel
private theorem chOk_24_3 : checkBochnerSegs 14013120 14369280 [(14013120, 14134144), (14134144, 14230464), (14230464, 14307200), (14307200, 14369280)] = true := by decide +kernel
theorem bochShardOk_24 (ξ : ℝ) (hlo : fixedVal bochBase ((13269440 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((14369280 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((13497856 : Int) * gridStep)
  · exact checkBochnerSegs_sound 13269440 13497856 _ chOk_24_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((13657856 : Int) * gridStep)
    · exact checkBochnerSegs_sound 13497856 13657856 _ chOk_24_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((14013120 : Int) * gridStep)
      · exact checkBochnerSegs_sound 13657856 14013120 _ chOk_24_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        exact checkBochnerSegs_sound 14013120 14369280 _ chOk_24_3 ξ hlo hhi

end C100a
