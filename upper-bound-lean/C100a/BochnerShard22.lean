module

public import C100a.BochnerSound
import C100a.BochnerShard53

@[expose] public section

namespace C100a

private theorem chOk_22_0 : checkBochnerSegs 10969088 10994880 [(10969088, 10972544), (10972544, 10977536), (10977536, 10984704), (10984704, 10994880)] = true := by decide +kernel
private theorem chOk_22_1 : checkBochnerSegs 10994880 11100160 [(10994880, 11009344), (11009344, 11029824), (11029824, 11058880), (11058880, 11100160)] = true := by decide +kernel
private theorem chOk_22_2 : checkBochnerSegs 11100160 11530624 [(11100160, 11158720), (11158720, 11241280), (11241280, 11356480), (11356480, 11530624)] = true := by decide +kernel
private theorem chOk_22_3 : checkBochnerSegs 11530624 12122624 [(11530624, 11734784), (11734784, 11914624), (11914624, 12036608), (12036608, 12122624)] = true := by decide +kernel
theorem bochShardOk_22 (ξ : ℝ) (hlo : fixedVal bochBase ((10969088 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((12122624 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((10994880 : Int) * gridStep)
  · exact checkBochnerSegs_sound 10969088 10994880 _ chOk_22_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((11100160 : Int) * gridStep)
    · exact checkBochnerSegs_sound 10994880 11100160 _ chOk_22_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((11530624 : Int) * gridStep)
      · exact checkBochnerSegs_sound 11100160 11530624 _ chOk_22_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        exact checkBochnerSegs_sound 11530624 12122624 _ chOk_22_3 ξ hlo hhi

end C100a
