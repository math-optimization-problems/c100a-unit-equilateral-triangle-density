module

public import C100a.BochnerSound
import C100a.BochnerShard59

@[expose] public section

namespace C100a

private theorem chOk_61_0 : checkBochnerSegs 141772544 143347968 [(141772544, 142168128), (142168128, 142537472), (142537472, 142945664), (142945664, 143347968)] = true := by decide +kernel
private theorem chOk_61_1 : checkBochnerSegs 143347968 144782080 [(143347968, 143739648), (143739648, 144136832), (144136832, 144512320), (144512320, 144782080)] = true := by decide +kernel
private theorem chOk_61_2 : checkBochnerSegs 144782080 146268864 [(144782080, 145218560), (145218560, 145619904), (145619904, 145941888), (145941888, 146268864)] = true := by decide +kernel
private theorem chOk_61_3 : checkBochnerSegs 146268864 147691200 [(146268864, 146596352), (146596352, 147083648), (147083648, 147430848), (147430848, 147691200)] = true := by decide +kernel
theorem bochShardOk_61 (ξ : ℝ) (hlo : fixedVal bochBase ((141772544 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((147691200 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((143347968 : Int) * gridStep)
  · exact checkBochnerSegs_sound 141772544 143347968 _ chOk_61_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((144782080 : Int) * gridStep)
    · exact checkBochnerSegs_sound 143347968 144782080 _ chOk_61_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((146268864 : Int) * gridStep)
      · exact checkBochnerSegs_sound 144782080 146268864 _ chOk_61_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        exact checkBochnerSegs_sound 146268864 147691200 _ chOk_61_3 ξ hlo hhi

end C100a
