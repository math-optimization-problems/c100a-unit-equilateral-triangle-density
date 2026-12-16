module

public import C100a.BochnerSound
import C100a.BochnerShard21

@[expose] public section

namespace C100a

private theorem chOk_20_0 : checkBochnerSegs 10947456 10953536 [(10947456, 10950080), (10950080, 10951808), (10951808, 10952896), (10952896, 10953536)] = true := by decide +kernel
private theorem chOk_20_1 : checkBochnerSegs 10953536 10953856 [(10953536, 10953856)] = true := by decide +kernel
private theorem chOk_20_2 : checkBochnerSegs 10953856 10956416 [(10953856, 10955328), (10955328, 10956416)] = true := by decide +kernel
private theorem chOk_20_3 : checkBochnerSegs 10956416 10958016 [(10956416, 10957312), (10957312, 10958016)] = true := by decide +kernel
theorem bochShardOk_20 (ξ : ℝ) (hlo : fixedVal bochBase ((10947456 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((10958016 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((10953536 : Int) * gridStep)
  · exact checkBochnerSegs_sound 10947456 10953536 _ chOk_20_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((10953856 : Int) * gridStep)
    · exact checkBochnerSegs_sound 10953536 10953856 _ chOk_20_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((10956416 : Int) * gridStep)
      · exact checkBochnerSegs_sound 10953856 10956416 _ chOk_20_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        exact checkBochnerSegs_sound 10956416 10958016 _ chOk_20_3 ξ hlo hhi

end C100a
