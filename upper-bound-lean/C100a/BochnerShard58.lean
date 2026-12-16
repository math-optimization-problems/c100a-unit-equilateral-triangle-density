module

public import C100a.BochnerSound
import C100a.BochnerShard56

@[expose] public section

namespace C100a

private theorem chOk_58_0 : checkBochnerSegs 123936576 125178496 [(123936576, 124304832), (124304832, 124626304), (124626304, 124861952), (124861952, 125178496)] = true := by decide +kernel
private theorem chOk_58_1 : checkBochnerSegs 125178496 126712192 [(125178496, 125621952), (125621952, 125989824), (125989824, 126372800), (126372800, 126712192)] = true := by decide +kernel
private theorem chOk_58_2 : checkBochnerSegs 126712192 128149440 [(126712192, 127190976), (127190976, 127499072), (127499072, 127813312), (127813312, 128149440)] = true := by decide +kernel
private theorem chOk_58_3 : checkBochnerSegs 128149440 129643968 [(128149440, 128515648), (128515648, 128967680), (128967680, 129371968), (129371968, 129643968)] = true := by decide +kernel
theorem bochShardOk_58 (ξ : ℝ) (hlo : fixedVal bochBase ((123936576 : Int) * gridStep) ≤ ξ) (hhi : ξ ≤ fixedVal bochBase ((129643968 : Int) * gridStep)) : 0 ≤ bochnerG ξ := by
  by_cases hc0 : ξ ≤ fixedVal bochBase ((125178496 : Int) * gridStep)
  · exact checkBochnerSegs_sound 123936576 125178496 _ chOk_58_0 ξ hlo hc0
  · have hlo := le_of_not_ge hc0
    by_cases hc1 : ξ ≤ fixedVal bochBase ((126712192 : Int) * gridStep)
    · exact checkBochnerSegs_sound 125178496 126712192 _ chOk_58_1 ξ hlo hc1
    · have hlo := le_of_not_ge hc1
      by_cases hc2 : ξ ≤ fixedVal bochBase ((128149440 : Int) * gridStep)
      · exact checkBochnerSegs_sound 126712192 128149440 _ chOk_58_2 ξ hlo hc2
      · have hlo := le_of_not_ge hc2
        exact checkBochnerSegs_sound 128149440 129643968 _ chOk_58_3 ξ hlo hhi

end C100a
