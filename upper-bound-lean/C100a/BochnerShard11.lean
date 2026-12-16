module

public import C100a.BochnerSound
import C100a.BochnerShard52

@[expose] public section

namespace C100a

private theorem chOk_11_0 : checkBochnerSegs 4666432 4696192 [(4666432, 4671424), (4671424, 4677760), (4677760, 4685824), (4685824, 4696192)] = true := by decide +kernel
private theorem chOk_11_1 : checkBochnerSegs 4696192 4779904 [(4696192, 4709440), (4709440, 4726720), (4726720, 4749504), (4749504, 4779904)] = true := by decide +kernel
private theorem chOk_11_2 : checkBochnerSegs 4779904 5065920 [(4779904, 4820992), (4820992, 4877376), (4877376, 4955904), (4955904, 5065920)] = true := by decide +kernel
private theorem chOk_11_3 : checkBochnerSegs 5065920 5667968 [(5065920, 5213888), (5213888, 5375040), (5375040, 5525440), (5525440, 5667968)] = true := by decide +kernel
theorem bochShardOk_11 (ξ : ℝ) (hlo : fixedVal bochBase ((4666432 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((5667968 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((4696192 : Int) * gridStep)
  · exact checkBochnerSegs_sound 4666432 4696192 _ chOk_11_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((4779904 : Int) * gridStep)
    · exact checkBochnerSegs_sound 4696192 4779904 _ chOk_11_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((5065920 : Int) * gridStep)
      · exact checkBochnerSegs_sound 4779904 5065920 _ chOk_11_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        exact checkBochnerSegs_sound 5065920 5667968 _ chOk_11_3 ξ hlo hhi

end C100a
