module

public import C100a.BochnerSound
import C100a.BochnerShard10

@[expose] public section

namespace C100a

private theorem chOk_12_0 : checkBochnerSegs 5667968 5978176 [(5667968, 5787392), (5787392, 5875392), (5875392, 5936576), (5936576, 5978176)] = true := by decide +kernel
private theorem chOk_12_1 : checkBochnerSegs 5978176 6046400 [(5978176, 6006272), (6006272, 6025152), (6025152, 6037888), (6037888, 6046400)] = true := by decide +kernel
private theorem chOk_12_2 : checkBochnerSegs 6046400 6060288 [(6046400, 6052096), (6052096, 6055936), (6055936, 6058560), (6058560, 6060288)] = true := by decide +kernel
private theorem chOk_12_3 : checkBochnerSegs 6060288 6063232 [(6060288, 6061440), (6061440, 6062272), (6062272, 6062848), (6062848, 6063232)] = true := by decide +kernel
theorem bochShardOk_12 (ξ : ℝ) (hlo : fixedVal bochBase ((5667968 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((6063232 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((5978176 : Int) * gridStep)
  · exact checkBochnerSegs_sound 5667968 5978176 _ chOk_12_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((6046400 : Int) * gridStep)
    · exact checkBochnerSegs_sound 5978176 6046400 _ chOk_12_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((6060288 : Int) * gridStep)
      · exact checkBochnerSegs_sound 6046400 6060288 _ chOk_12_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        exact checkBochnerSegs_sound 6060288 6063232 _ chOk_12_3 ξ hlo hhi

end C100a
